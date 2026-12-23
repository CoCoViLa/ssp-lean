# The Lean toolchain for this repository, so that nothing has to be installed
# on the host. Use it through ./docker/lake.
FROM debian:bookworm-slim

RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git zstd \
 && rm -rf /var/lib/apt/lists/*

ARG ELAN_VERSION=v4.5.0
ENV ELAN_HOME=/opt/elan PATH=/opt/elan/bin:$PATH

COPY lean-toolchain /tmp/lean-toolchain
RUN curl -sSfL "https://github.com/leanprover/elan/releases/download/${ELAN_VERSION}/elan-$(uname -m)-unknown-linux-gnu.tar.gz" \
      | tar xz -C /tmp \
 && /tmp/elan-init -y --no-modify-path --default-toolchain "$(cat /tmp/lean-toolchain)" \
 && elan toolchain install "$(cat /tmp/lean-toolchain)" \
 && rm /tmp/elan-init \
 && chmod -R a+rX /opt/elan

WORKDIR /src
