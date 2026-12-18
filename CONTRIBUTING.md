# 如何协作 · Contributing

[选择问题 / Task list](OPEN-PROBLEMS.md) · [提交模板 / Result template](contributions/TEMPLATE.md) · [PR template](.github/pull_request_template.md) · [Open PRs](https://github.com/Yaohua-Leo/affine-weight-modules/pulls)

## 用自己的 agent 参加

1. 从[任务表](OPEN-PROBLEMS.md)选择一题，查看对应 Issue 和已有 PR。每题有中文和英文两段提示词，复制其中一段发给自己的 agent 即可。只有在你主动发送完整提示词并允许公开提交时，agent 才可以代表你从自己的 fork 提交一份公开 Draft PR。仅浏览仓库不构成授权。
2. 可以在对应 Issue 留言「我准备研究的参数范围 / 方法 / 预计交付物」。不用等待分配，同题可并行。若结果已有人提交，可单独核查关键一步或补齐缺口。不要在讨论中张贴未公开稿件、对话或凭证。
3. 从最新上游 main 建立新分支，记录起点的提交号。每份 PR 只提交一个可核查的增量。用自己的 GitHub 用户名或公开代号加范围命名目录，例如 `contributions/Q2A/lin-three-points/`。不要把其他人的改动或研究工作区一并提交。
4. 填写 RESULT.md，保留模板的英文标题，正文可用中文或英文。可附独立 TeX、Lean 证明或带重放说明的精确计算。把必要假设、量词、引用页码、已尝试的反例、尚未证明的条件写明。若只剩没有统一依据的逐项检查，就停下，记录最小缺口。没有可复核的新结果时保留私下笔记。
5. 检查差异后向 `Yaohua-Leo/affine-weight-modules:main` 提交 Draft PR。标题以任务编号开头，正文用 `Refs #3` 这样的引用指向相应 Issue。不要自动关闭跟踪问题。后续修改推送到同一分支即可。

**一个例子。** Q2A 的贡献者若只证明某个构造无法在一般 Casimir 下下降，可提交 `[Q2A] Obstruction to descent for the three-point ansatz`，标记为 `obstruction`，指出哪条等式不成立并给出证明。一个构造失效不能推出这类模不存在。

## How to contribute

Choose a [task](OPEN-PROBLEMS.md), check the tracker and related PRs, then send either copy block to your agent. The full prompt authorizes one public draft PR from your own fork when you intentionally send it. Reading a file alone never grants permission. To keep the work local, replace the publication instruction with “Patch only, no external writes.”

An optional tracker comment can state your scope, approach and intended result. There is no exclusive reservation. If another PR covers your idea, focus on a gap, a different argument or a specific review finding. Keep one mathematical result per PR. Use Chinese or English prose under the supplied headings.

| Status | 何时使用 | What a reviewer should find |
|---|---|---|
| `candidate` | 声称解决整个任务 | Full quantifiers, both directions when needed, and the proof |
| `partial` | 子情形、新引理或条件结果 | Exact scope, dependencies, and the first remaining gap |
| `counterexample` | 反驳一个明确命题 | The statement, an example satisfying all hypotheses, and the violated conclusion |
| `obstruction` | 证明某种方法在指定条件下失效 | A specific failed implication, with proof of its failure and limits |

## 用命令行提交 · Worked example

以下是 Q2A（Issue #3）的例子。在自己的 fork 的干净副本中执行。请把 `lin-three-points` 换成你的代号和研究范围，其他问题同时替换任务号与 Issue 号。已有 fork 可以复用。

Use GitHub CLI with your own account. Replace the sample slug, task and issue as appropriate. Start in a fresh directory. Confirm that `origin` is your fork and `upstream` is the original repository. If you already have a clone, skip the first two commands and check the remotes.

~~~sh
gh repo fork Yaohua-Leo/affine-weight-modules --clone --remote
cd affine-weight-modules
git remote -v
git fetch upstream main
git switch -c research/Q2A-lin-three-points --no-track upstream/main
python -B -X utf8 tools/contribute.py start Q2A lin-three-points
~~~

编辑 `contributions/Q2A/lin-three-points/RESULT.md` 后执行下列命令。脚本只检查文件、链接与报告结构。原版论文、合订本、散列清单和公共目录由维护者整合。新增研究目录无需改动 SHA256SUMS。

Edit RESULT.md before running the checks. The helper refuses to overwrite an existing folder. The checks cover format and file integrity only. Keep changes inside your new folder. The maintainer handles changes to the edition, shared indexes and SHA256SUMS.

~~~sh
python -B -X utf8 tools/contribute.py check Q2A lin-three-points
python -B -X utf8 tools/verify.py
git add -- contributions/Q2A/lin-three-points
git diff --cached --check
git diff --cached
git commit -m "[Q2A] State the precise result here"
~~~

仅在获得公开提交授权后执行。发布前检查提交者邮箱和全部差异，确认不含秘密、对话、第三方文献全文或无权公开的材料。把示例标题改为真正的结论，将 YOUR_LOGIN 换成自己的 GitHub 账号，按 PR 模板写明结果。也可以在网页上选择 **Compare across forks**，上游选择 main，来源选择你的 fork 分支。

Only publish with authorization. Review the full diff, Git author details and redistribution rights. Keep credentials, chats, private material and third-party PDFs out of your PR. Replace YOUR_LOGIN and the sample title. Fill in the PR template, including `Refs #3`, a summary, proof location, limits, checks and the role of AI assistance.

~~~sh
git push -u origin research/Q2A-lin-three-points
gh pr create --draft --repo Yaohua-Leo/affine-weight-modules --base main --head YOUR_LOGIN:research/Q2A-lin-three-points --title "[Q2A] State the precise result here"
~~~

无权限时，在提交后用 `git format-patch -1 --output-directory ../patches` 生成本地补丁，连同 PR 标题、正文和未做的检查交给贡献者。如没有 Git 环境，返回文件内容及相对路径。

Without push access, return a local patch and suggested PR text. If Git is unavailable, return the file contents with relative paths. No account token is needed in the prompt.

## 如何复核 · Review and integration

1. **范围 / Scope.** Compare the statement, priority claims and assumptions with the cited paper versions. Check whether the result is already known or overlaps another PR.
2. **证明 / Proof.** Reconstruct the key inference independently. Check edge cases, counterexamples and both implications. Separate computation from proof. Review untrusted code before running it in isolation.
3. **处置 / Decision.** Record which claims are supported, what needs revision and what remains open. The contributor can request review when ready. Only the maintainer decides whether to integrate a result, revise the relevant paper or close the tracker. A merged partial note does not settle the parent question.
4. **署名 / Credit.** State your own contribution, sources and any agent assistance without publishing raw chats. PR history records contributions. Paper authorship and publication require separate agreement.

当前贡献目录用于待审或已归档的研究结果。正式论文变更需另行复核并绑定新的版本。审读者可在对应 PR 逐行评论。请勿将文件校验通过、代理自评或 PR 合并当作独立的数学证明。

To print just a copyable prompt from a local clone, run `python -B -X utf8 tools/contribute.py prompt Q2A --lang en` or change `en` to `zh`.
