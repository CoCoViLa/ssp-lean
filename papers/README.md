# Papers

The PDFs are in `papers/pdf/`, named author-year-topic. Most of them may be read freely but not
redistributed, so check the licences before making this repository public: a PDF
stays in the git history after it is deleted.
Bibliography: [`references.bib`](references.bib).

Comments in the Lean code cite by key, such as `[Grigorenko2010, Def. 4.8]`. The
keys are in the table and in the bibliography. Pages are the printed ones.

"Read" says whether the paper itself was read for this formalization. The other
entries are placed by title, abstract or citation, and their role has to be
checked against the text.

| Paper | Key and PDF | Read | Role |
|---|---|---|---|
| Mints, Tyugu 1982, [Justification of the structural synthesis of programs](https://doi.org/10.1016/0167-6423(83)90016-3) | [MintsTyugu1982Justification](pdf/mints-tyugu-1982-justification.pdf) | sections 3 to 5, appendix | Rules, program extraction, and completeness: `Derives`, `eval`, `IsModel`, `entails_iff_derives` (Theorem 1), `derives_iff_entails` (Theorem 2) |
| Mints, Tyugu 1982, [The completeness of structural synthesis rules](https://m.mathnet.ru/eng/dan45142) | [MintsTyugu1982Completeness](pdf/mints-tyugu-1982-completeness-ru.pdf) (Russian) | yes | Theorem 1: the SSP rules derive exactly what intuitionistic natural deduction derives. `Derives` states the rules without the program terms, and `derives_iff_entails` is this theorem |
| Mints 1984, Structural synthesis with independent subtasks and the modal logic S4 (in Russian), Proc. Estonian Acad. Sci. 33(2), 147–151 | missing | no | Independent subtasks (not formalized yet), according to Mints and Tyugu 1990 |
| Mints, Tyugu 1990, [Propositional logic programming and the PRIZ system](https://doi.org/10.1016/0743-1066(90)90039-8) | [MintsTyugu1990](pdf/mints-tyugu-1990-propositional-logic-programming.pdf) | sections 1 to 3 | Overview: the logic, the search and its complexity; independent subtasks and S4 |
| Mints 1991, Propositional logic programming, in Machine Intelligence 12 | missing | no | Independent subtasks and S4, according to Matskin and Tyugu 2001 |
| Matskin, Tyugu 2001, [Strategies of structural synthesis of programs and its extensions](https://www.cai.sk/ojs/index.php/cai/article/view/508) | [MatskinTyugu2001](pdf/matskin-tyugu-2001-strategies.pdf) | sections 3 and 5.2 | Rules, search, independent subtasks: `Derives`, `search` |
| Grigorenko 2010, [Higher-order attribute semantics of flat languages](https://digikogu.taltech.ee/en/Download/cb38607a-1901-4816-b4b9-a92fe7dd4659/HigherOrderAttributeSemanticsofFlatLanguages.pdf) (thesis) | [Grigorenko2010](pdf/grigorenko-2010-thesis.pdf) | chapters 4 and 8, section 6.5 | Attribute models, solvable subtasks, planning: `Rel`, `Derives`, `search` |
| Grigorenko, Tyugu 2010, [Higher-order attribute semantics of flat declarative languages](https://www.cai.sk/ojs/index.php/cai/article/view/83) | [GrigorenkoTyugu2010](pdf/grigorenko-tyugu-2010-attribute-semantics.pdf) | no | As the thesis |
| Statman 1979, [Intuitionistic propositional logic is polynomial-space complete](https://doi.org/10.1016/0304-3975(79)90006-9) | [Statman1979](pdf/statman-1979-ipl-pspace.pdf) | no | Why the search cannot be fast in general |
| Tyugu 1991, [Higher order dataflow schemas](https://doi.org/10.1016/0304-3975(91)90306-M) | [Tyugu1991](pdf/tyugu-1991-dataflow-schemas.pdf) | no | Background |
| Trufaș 2024, [Intuitionistic propositional logic in Lean](https://arxiv.org/abs/2410.23765) | [Trufas2024](pdf/trufas-2024-ipl-lean.pdf) | no | Related formalization |
| Guo, Chen, Bentzen 2023, [Verified completeness in Henkin-style for intuitionistic propositional logic](https://arxiv.org/abs/2310.01916) | [GuoChenBentzen2023](pdf/guo-chen-bentzen-2023-ipl-completeness.pdf) | no | Related formalization |

## Where the formalization departs from the thesis

- **Recomputing.** The thesis defines when a subtask is solvable in a state
  (Definition 4.9), not which program solves it. Here the body must compute again
  what depends on the subtask's inputs. `derivable_iff_accepted` shows that the
  same problems stay solvable.
- **No limit on nesting.** The thesis forbids repeating a subtask in a branch, or
  limits the depth (section 6.5). Here the search nests only when a subtask's
  inputs are not all given yet, which ends by itself and misses nothing.
