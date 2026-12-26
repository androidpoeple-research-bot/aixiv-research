# 云梯研究对等许可证（2026-12-26 版）（Open Ladder Reciprocal Research License, 2026-12-26）

`SPDX-License-Identifier: LicenseRef-Open-Ladder-2026-12-26`

> **通俗导读（无约束力）**
> 本通俗摘要仅供阅读参考，不具任何法律效力或解释效力（包括第 8 条项下），亦不得用于解释、扩大或限缩下文具有约束力的中英文许可证正文；一切权利义务均以正文为准。
>
> - **允许商用，不设“非商业”限制**：只要您不是“受限主体”，就可以免费使用、修改、分发和商用本“作品”。
> - **谁拿不到许可**：对外提供商业大模型/生成式 AI 服务，却禁止公众做基础 AI 研究（或搞非对称 VIP 门控）的实体、其相关 AI 关联方及代表其行事的人员，不享有本许可证授予的任何权利。
> - **怎么恢复资格**：公开且实质性撤回全部“公开研究限制”，并连续保持 **30 个日历日**公开可验证后，自次日自动恢复未来授权（此前未经授权行为的责任不免除）。
> - **普通用户与合规云不受连累**：正常开源托管、向公众卖产品或 SaaS 不用排查客户背景；使用承诺“不拿客户输入去训练/微调/蒸馏/评测”的合规云或 API 处理本作品也允许。
> - **保留标识与 CMI**：分发以及任何抓取、清洗、训练或蒸馏管线中，都必须保留许可证和权利管理信息（CMI，含 SPDX 标识符），不得故意剥离，也不得绕开第 3(a) 条转授给受限主体。
> - **违约仅有一次补救机会**：非受限主体首次违约在收到书面通知后 **30 个日历日**内纠正可保住权利；若补救期内变成受限主体，30 天倒计时**不会暂停**。

> **Plain-Language Summary (Non-Binding)**
> This plain-language summary is provided solely for convenience, has no legal force or interpretive effect (including under Section 8), and may not be used to construe, expand, or limit any provision of the binding Chinese and English License text below, which solely governs.
>
> - **Commercial use is allowed (no NC restriction):** As long as you are not a Restricted Entity, you may freely use, modify, distribute, and commercialize the Work.
> - **Who gets no license:** Organizations offering commercial foundation models or generative AI services that block public foundational AI research (or use asymmetric VIP gating)—plus their AI-linked Affiliates and anyone acting for them—receive no license.
> - **How to regain access:** Publicly and substantively lift all Public Research Restrictions and keep them verifiably lifted for **30 consecutive calendar days**. Prospective rights resume the day after day 30 (prior unauthorized acts remain liable).
> - **Ordinary distribution & compliant clouds are safe:** Public hosting and selling products or SaaS to the public require no customer background checks. Using a cloud or API provider bound not to train, fine-tune, distill, or evaluate on your inputs is allowed.
> - **Keep notices and CMI intact:** Keep this License and Copyright Management Information (CMI, including SPDX headers) intact during distribution and in any scraping, cleaning, training, or distillation pipeline. You cannot relicense around Section 3(a) for a Restricted Entity.
> - **One cure chance for breaches:** Non-Restricted Entities get **30 calendar days** after written notice to cure a first breach. Becoming a Restricted Entity during that window does **not** pause the 30-day clock.

---

## 中文版（Chinese Version）

**云梯研究对等许可证（2026-12-26 版）**

您复制、使用、修改或分发本“作品”，均受云梯研究对等许可证（2026-12-26 版）（“本许可证”）约束。本许可证以发布日期作为版本号，属于源码可用研究对等许可证，并非开放源代码促进会（OSI）认证的开源许可证。

### 0. 定义

- **“作品”（Work）**：按本许可证发布的源代码、目标代码、文档、技术规范、形式化证明、基准测试代码及随附文件。
- **“贡献”（Contribution）**：“贡献者”有意提交以纳入“作品”的原始作品及其修改或补充。
- **“贡献者”（Contributor）**：向“作品”提交“贡献”的版权人，或其授权的自然人、法人、非法人组织或其他依法能承担民事权利义务的实体。
- **“您”（You）**：行使本许可证权利的自然人、法人、非法人组织或其他依法能承担民事权利义务的实体。“您”仅指具有法律主体资格的个人或组织，不包括软件程序、AI 模型、自动化抓取程序或其他自动化系统本身。
- **“关联实体”（Affiliate）**：同时满足以下两项条件的其他法律实体：
  1. **存在控制关系**：直接或间接控制一方、受其控制或受共同控制。“控制”指：（i）直接或间接持有超过 **50%** 的表决权股份或权益；或（ii）通过信托、章程、特别表决权股或合同，有权任免多数董事会成员或主导经营管理与政策。
  2. **存在 AI 业务关联**：与该方处于同一 AI 模型业务线，或共享 AI 研发资源、训练或评测数据、算力或模型资产。
  - **两类不连坐例外**：
    1. **财务投资隔离**：仅被同一财务投资基金、私募股权机构或主权财富基金共同持股，且算力、代码仓库与研发人员保持有效隔离的独立被投资企业，不仅因共同财务持股而互为“关联实体”。
    2. **隔离业务线豁免**：同一企业集团内，与受限模型业务线在模型权重、训练/评测数据管线、算力与研发人员方面保持可验证的逻辑与操作隔离的独立云托管、基础设施或独立模型业务单元/子公司，不因集团归属而自动连坐成为“关联实体”或“受限主体”。
- **“公开研究限制”（Public Research Restriction）**：对外提供商业基础模型或生成式 AI 服务的法律实体或其“关联实体”实施的以下任一行为：
  1. **普遍禁止或变相禁止**：通过公开的服务条款、可接受使用政策或公开技术限制，阻止公众将其商业服务、API 或公开发布的模型用于基础 AI 研发（例如大模型或多模态基础模型的预训练、分词器、模型架构、优化器或规模扩展规律研究），包括：
     - 无条件禁止；
     - 设置缺乏客观标准的自由裁量事先审批门槛；或
     - 通过专门针对研究用途的惩罚性定价或配额构成实质性禁止。
  2. **非对称 VIP 门控**：在对一般公众维持上述研究或能力限制的同时，仅向少数选定商业合作方、战略投资方或特权 VIP 客户开放同等或更高的研究与能力访问权限。以下严格限时的安全港**不算**门控：
     - （a）面向独立安全研究人员或红队的发布前安全与红队测试，持续不超过 **90 个日历日**；
     - （b）面向独立学术机构的同行评审或可复现性评审，持续不超过 **180 个日历日**。
  - **合理安全边界**：严格限定于最小必要范围的合理限制不算违禁，例如防止绕过公开 API 或配额的未经授权自动化大规模采集、逐字或实质性复制商业模型参数，或违法滥用。但不得借此变相全面禁止独立的基础 AI 研发。
- **“受限主体”（Restricted Entity）**：在行使本许可证权利时，正在实施“公开研究限制”的法律实体、其“关联实体”，以及直接或通过多层代理关系代表该实体或其“关联实体”行事（或受其指示行事）的董事、高管、雇员、承包商或代理人。
- **“权利管理信息”（Copyright Management Information, CMI）**：随附于“作品”或其任何文件、代码仓库或元数据中的许可证全文、SPDX 许可证标识符（如 `SPDX-License-Identifier: LicenseRef-Open-Ladder-2026-12-26`）、版权声明、作者与来源标识、数字对象标识符（DOI）及机器可读许可证元数据，包括美国《版权法》第 17 编第 1202(c) 条（`17 U.S.C. §1202(c)`）及适用司法辖区同等法律所保护的信息。

### 1. 授予版权许可

只要您不是“受限主体”，并严格满足第 3 条（研究对等条件）和第 5 条（分发、权利管理信息与贡献条款）的条件，每位“贡献者”向您授予永久、全球、免费、非独占、不可撤销（第 3(a) 条及第 7 条规定的中止或终止情形除外）的版权许可。您可以复制、使用、修改、分发“作品”或创作其衍生作品。

### 2. 授予专利许可

只要您不是“受限主体”，并严格满足第 3 条和第 5 条的条件，每位“贡献者”向您授予永久、全球、免费、非独占、不可撤销（本条下款、第 3(a) 条及第 7 条规定的中止或终止情形除外）的专利许可，允许您制造、委托制造、使用、许诺销售、销售、进口或以其他方式转让其“贡献”及包含该“贡献”的“作品”。本许可仅覆盖该“贡献者”有权许可、且因使用其“贡献”本身（或将其与提交时的“作品”结合）而必然侵犯的专利权利要求。

如果您或您的“关联实体”直接或间接对任何实体提起专利诉讼（含交叉诉讼或反诉），主张“作品”或其任何“贡献”构成直接或间接专利侵权，则本许可证授予您及该提起诉讼的“关联实体”的全部**专利许可**自起诉之日起自动终止。只要您继续遵守本许可证，第 1 条的版权许可不受影响。

### 3. 研究对等条件与例外情形

- **（a）对等前提与连续 30 日恢复观察期。**
  - 您在行使权利时不属于“受限主体”，是获得第 1 条和第 2 条授权的**前提条件**。在您属于“受限主体”期间，本许可证不向您授予任何版权或专利许可。
  - **恢复条件**：原“受限主体”及其全部“关联实体”公开且实质性撤回全部“公开研究限制”（含非对称 VIP 门控）后，必须**连续满 30 个日历日**保持该公开可验证的撤回状态。期间只要重新施加任何限制，30 日计时即归零重算。
  - **生效时间与既往责任**：连续满 30 个日历日后，只要该主体不存在依据第 7 条尚未纠正的独立违约，也没有生效中的永久终止，其未来期间的授权自第 30 日届满次日自动生效。此恢复不免除此前未经授权行为的法律责任。
- **（b）独立第三方、商业推理服务与按模型/行为隔离的云宿主例外。**
  - 非“受限主体”的独立第三方被许可方，可以出于自身非代理目的，使用自选的开发工具、IDE 或商业云/API 推理服务处理“作品”。
  - **合规服务商的有限技术许可**：若该商业推理或云托管服务通过具有法律约束力的公开条款或客户合同，承诺**不**将客户输入用于模型训练、微调、蒸馏或评测（包括零数据留存、企业合规接口，或与受限模型线保持可验证隔离的按模型线/行为边界隔离的独立云托管或推理业务线），则该服务商仅在以下范围内享有有限技术许可：
    - （i）完成该次实时推理或托管请求所必需的内存瞬时复制与处理；
    - （ii）用于运行加速的短期临时提示词缓存（不得作为持久数据集存储）；
    - （iii）仅为自动化安全审查、滥用监测、日常运维计费、故障排除或法定合规义务而留存日志。
  - **严格禁令**：上述日志绝不得用于模型训练、微调、蒸馏或评测；绝不得跨隔离边界流向受限模型业务线；除安全合规审查或响应客户支持请求外，不得用于人工审阅。
  - **不复活永久终止**：本款不向已依据第 7 条永久终止权利的任何主体恢复第 1 条或第 2 条的一般许可。
- **（c）公开托管与正常商业流通例外。**
  - 将“作品”托管于公开代码仓库、镜像站或网站，或在正常公开商业渠道向公众销售、分发包含“作品”的产品或软件即服务（SaaS），不构成本许可证违约；您无需对普通公开客户核查股权、关联关系、雇员或承包商背景。
  - 但任何被许可方不得为规避第 3(a) 条，故意作为中介或代理人向“受限主体”定向转授或提供“作品”。
- **（d）法定权利与技术保留边界。**
  - 本许可证不影响或减损适用法律项下不可放弃的法定例外（如法定科研文本与数据挖掘例外或合理使用抗辩），也不主张非记忆化的统计模型参数本身自动构成版权法意义上的衍生作品。
  - 版权人可在自托管网站、分发门户或元数据中另行部署符合机器可读标准的技术保留声明（如抓取控制声明、TDM 权利保留或协议级技术声明）或独立受控访问协议。

### 4. 无商标许可

本许可证不授予您使用任何“贡献者”商号、商标、服务标志或产品名称的权利，但为履行第 5 条合理且惯常的来源说明和声明保留义务所必需的除外。

### 5. 分发条件、权利管理信息保护与贡献提交

- **（a）分发、衍生作品与权利管理信息（CMI）保护。** 您以源代码或目标代码形式分发“作品”或其衍生作品，或将其纳入数据处理管线，必须同时满足以下三项条件：
  1. **随附完整许可证**：向所有接收者提供本许可证的完整副本。
  2. **完整保留声明与 CMI**：完整保留原有的版权、专利、商标、来源说明、免责声明及“权利管理信息（CMI）”（含 `17 U.S.C. §1202(c)` 保护的信息）。无论是否对外分发，严禁在任何网络抓取、数据入库、语料清洗、合成数据生成、模型训练或蒸馏管线中故意删除、剥离、隐匿或篡改 CMI（包括 `SPDX-License-Identifier` 头与许可证元数据）。
  3. **保持对等约束，禁止绕道转授**：“作品”本身，以及衍生作品中包含“作品”受版权保护元素的部分，必须继续受第 3(a) 条约束，不得通过变更许可证向“受限主体”转授或变相转让权利。
  - 任何企图向“受限主体”进行的再许可或权利让渡均属无效。
- **（b）贡献提交。** 除非您在提交时明确书面声明另有约定，您有意提交给版权人或其授权维护者以纳入“作品”的“贡献”，均按本许可证授权，不附带额外条件。

### 6. 免责声明与责任限制

在适用法律允许的最大范围内，“作品”按“现状”提供，不附带任何明示或默示担保（包括适销性、特定用途适用性及不侵权的默示担保）。在适用法律允许的最大范围内，无论基于合同、侵权或其他法律理论，“贡献者”均不对因使用或无法使用“作品”引起的任何直接、间接、偶然、特殊、惩戒性或后果性损害承担责任；但造成人身损害、因故意或重大过失造成财产损失，或适用法律禁止免除或限制的其他责任除外。

### 7. 终止、补救与可分割性

- **（a）书面通知、补救期与中止时的计时规则。** 非“受限主体”违反第 3(c) 条或第 5 条（含故意剥离 CMI）的，权利受影响的版权人或“贡献者”可通过电子邮件或挂号信（缺乏有效直接联系方式时，可通过公开代码仓库的公开 issue 或 PR）发出书面违约通知：
  1. **善意自行纠正**：仅限非故意、善意的违约（**滚动 12 个月**内不超过一次，且已删除或停用未经授权副本）。在收到书面通知前自行纠正的，不消耗下述首次补救机会。
  2. **首次 30 日补救期**：首次违约在收到书面通知后 **30 个日历日**内纠正的，权利持续有效（无中断、不溯及终止），但首次补救机会随之用尽。逾期未纠正的，权利于第 30 日届满时永久自动终止。
  3. **重复违约**：首次补救机会用尽后再次违约，或在 30 日补救期进行期间再收到新的独立违约书面通知的，权利自收到该书面通知之日起立即永久终止。
  4. **中止期间补救期不暂停**：若您在 30 日补救期内成为“受限主体”，权利立即按第 3(a) 条中止。**但该 30 日补救期继续计算，不因中止而暂停、延长、重置或视为已纠正。** 无论此后是否撤回“公开研究限制”或满 30 日恢复观察期，逾期未纠正的独立违约仍于第 30 日届满时永久终止；撤回限制永远不能恢复已按本条永久终止的权利。
- **（b）下游不受牵连。** 任何一方的权利终止，不影响此前已合法获得“作品”并持续遵守本许可证的下游接收者的权利。
- **（c）可分割性。** 若本许可证任何条款在特定司法辖区被有管辖权的法院裁定无效或不可执行，该条款应在法律允许的最大范围内缩限解释以实现原意，其余条款继续完全有效。但是，任何条款的无效均不得解释为向正在实施“公开研究限制”的“受限主体”授予、扩大或保留第 1 条或第 2 条项下的任何许可。

### 8. 语言与解释

本许可证以中文和英文书就，两个版本具有同等法律效力。如中英文表述存在冲突或歧义：涉及第 3(b) 条至第 3(d) 条例外情形的，以最能充分保护善意独立第三方与正常商业流通的版本为准；涉及第 3(a) 条或本许可证任何其他条款（包括第 0 条定义、第 1–2 条及第 4–7 条）的，以最能完整实现研究对等条件及本许可证核心结构的版本为准。

---

## English Version

**Open Ladder Reciprocal Research License (2026-12-26)**

Your reproduction, use, modification, or distribution of the "Work" is governed by the Open Ladder Reciprocal Research License (2026-12-26) (this "License"). This License uses its release date as its version identifier. It is a source-available reciprocal research license, not an Open Source license approved by the Open Source Initiative (OSI).

### 0. Definitions

- **"Work"**: The software source code, object code, documentation, technical specifications, formal proofs, benchmark code, and accompanying files released under this License.
- **"Contribution"**: Any original work of authorship, including modifications or additions, intentionally submitted by a Contributor for inclusion in the Work.
- **"Contributor"**: Any copyright owner—or any natural person, legal person, unincorporated organization, or other entity capable of holding legal rights and obligations under applicable law authorized by the copyright owner—that submits a Contribution to the Work.
- **"You"**: A natural person, legal person, unincorporated organization, or other entity capable of holding legal rights and obligations under applicable law exercising permissions under this License. "You" refers only to legally recognized persons or organizations, never to any software program, AI model, automated scraper, or other automated system itself.
- **"Affiliate"**: Another legal entity that meets **both** requirements below:
  1. **Control**: It directly or indirectly controls, is controlled by, or shares common control with the entity. "Control" means either: (i) directly or indirectly owning more than **50%** of voting securities or equity interests; or (ii) holding power (by trust, charter, special voting shares, or contract) to appoint or remove a majority of the board of directors or direct management or policies.
  2. **AI-line link**: It operates in the same AI model business line, or shares AI R&D resources, training or evaluation data, computing resources, or model assets with that entity.
  - **Two non-spillover carve-outs**:
    1. **Passive financial investors**: Independent portfolio entities commonly owned by the same financial investment fund, private equity firm, or sovereign wealth fund are not Affiliates of each other solely because of that common financial ownership, provided they effectively separate computing resources, code repositories, and R&D personnel.
    2. **Isolated business lines**: Within a corporate group, a cloud hosting, infrastructure, or separate model business unit or subsidiary that maintains verifiable logical and operational isolation from any restricted model line—across model weights, training/evaluation data pipelines, computing resources, and R&D personnel—is not automatically deemed an Affiliate or Restricted Entity solely by corporate group affiliation.
- **"Public Research Restriction"**: Either practice below imposed by a legal entity (or its Affiliate) offering a commercial foundation model or generative AI service:
  1. **General or constructive ban**: Public terms of service, acceptable-use policies, or public technical restrictions that prohibit public users from using its commercial services, APIs, or publicly released models for foundational AI R&D (such as pretraining, tokenizers, model architectures, optimizers, or scaling-law research for large language models or multimodal foundation models). This includes:
     - unconditional bans;
     - discretionary prior-approval gates lacking objective criteria; or
     - punitive, research-targeted pricing or quota barriers amounting to a constructive ban.
  2. **Asymmetric VIP gating**: Maintaining any of the foregoing research or capability restrictions against general public users of a publicly released or commercial foundation model or service while selectively granting equal or greater research or capability access to favored commercial partners, strategic investors, or VIP customers. Two strict, time-bounded safe harbors are **excluded**:
     - (a) pre-release safety and red-teaming evaluations by independent security researchers lasting no more than **90 calendar days**; and
     - (b) academic peer-review or reproducibility evaluations by independent academic institutions lasting no more than **180 calendar days**.
  - **Narrow security carve-out**: Reasonable restrictions strictly and narrowly tailored to stop unauthorized automated bulk data collection bypassing published APIs or quotas, exact or substantially exact reproduction of commercial model parameters, or unlawful abuse are excluded—provided they are never used as a disguised blanket ban on independent foundational AI R&D.
- **"Restricted Entity"**: At the time of exercising rights under this License, any legal entity currently imposing a Public Research Restriction, its Affiliates, and any director, officer, employee, contractor, or agent acting (directly or through one or more tiers of agency) for, on behalf of, or at the direction of such entity or its Affiliates.
- **"Copyright Management Information" (CMI)**: The full text of this License, SPDX license identifiers (including `SPDX-License-Identifier: LicenseRef-Open-Ladder-2026-12-26`), copyright notices, authorship and attribution notices, Digital Object Identifiers (DOIs), and machine-readable license metadata accompanying the Work or any file or repository of the Work, including within the meaning of `17 U.S.C. §1202(c)` and equivalent statutory protections in applicable jurisdictions.

### 1. Grant of Copyright License

Provided You are not a Restricted Entity and You meet the conditions in Section 3 (Research Reciprocity Condition) and Section 5 (Distribution, CMI Protection, and Contributions), each Contributor grants You a perpetual, worldwide, non-exclusive, royalty-free, irrevocable copyright license (except for suspension or termination as expressly stated in Sections 3(a) and 7). You may reproduce, use, modify, distribute, and create derivative works of the Work.

### 2. Grant of Patent License

Provided You are not a Restricted Entity and You meet the conditions in Sections 3 and 5, each Contributor grants You a perpetual, worldwide, non-exclusive, royalty-free, irrevocable patent license (except for suspension or termination as expressly stated in this Section, Section 3(a), and Section 7) to make, have made, use, offer to sell, sell, import, and otherwise transfer its Contribution and the Work containing it. This grant covers only patent claims licensable by that Contributor that are necessarily infringed by its Contribution alone or combined with the Work as submitted.

If You or Your Affiliate files patent litigation (including a cross-claim or counterclaim) against any entity alleging that the Work or any Contribution constitutes direct, contributory, or induced patent infringement, all **patent licenses** granted to You and that litigating Affiliate under this License automatically terminate on the filing date. Your Section 1 copyright license remains unaffected so long as You stay otherwise compliant.

### 3. Research Reciprocity Condition and Exceptions

- **(a) Reciprocity Condition and 30-Day Restoration Window.**
  - Not being a Restricted Entity at the time of exercising rights is a **condition precedent** to the grants in Sections 1 and 2. No copyright or patent license under Sections 1 or 2 is granted to any party while it is a Restricted Entity.
  - **How to restore prospective rights**: After a former Restricted Entity and all of its Affiliates publicly and substantively lift all Public Research Restrictions (including any Asymmetric VIP Gating), they must maintain that publicly verifiable lift continuously for **30 consecutive calendar days**. Any re-imposition during that window resets the 30-day clock to zero.
  - **When rights vest & prior acts**: Once day 30 completes—provided the entity has no uncured independent breach and no permanent termination in effect under Section 7—prospective grants automatically vest on the day after day 30. Restoration never excuses liability for prior unauthorized acts.
- **(b) Independent Third-Party, Commercial Inference, and Per-Model Isolated Cloud Host Exception.**
  - An independent third-party licensee (not a Restricted Entity) may use its chosen development tools, IDEs, or commercial cloud or API inference services to process the Work for its own non-proxy purposes.
  - **Limited technical permission for compliant providers**: Where that licensee processes the Work through a commercial inference or cloud hosting service bound by legally binding public terms or a customer contract **not** to use customer inputs for model training, fine-tuning, distillation, or evaluation (including zero-data-retention, enterprise compliance APIs, or a per-model or behavior-scoped cloud hosting or inference line verifiably isolated from any restricted model line), the provider receives a strictly limited technical permission solely for:
    - (i) transient in-memory copying and processing necessary to fulfill that real-time inference or hosting request;
    - (ii) temporary operational prompt caching (never persistent dataset storage); and
    - (iii) logs kept strictly for automated security review, abuse monitoring, routine operations, billing, diagnostics, or mandatory legal compliance.
  - **Hard bans on logs**: Such logs may never be used for model training, fine-tuning, distillation, or evaluation; transferred across the isolation boundary to a restricted model line; or reviewed by humans except for security compliance or customer-requested support.
  - **No revival**: This subsection never restores general Section 1 or 2 rights to any party permanently terminated under Section 7.
- **(c) Public Hosting and Ordinary Commercial Distribution Exception.**
  - Hosting or publishing the Work on a public repository, mirror, or website, or selling or distributing a product or SaaS offering incorporating the Work to the general public through ordinary commercial channels, does not breach this License. Licensees have no duty to verify the ownership, affiliations, or employee or contractor background of general commercial customers.
  - However, no licensee may intentionally act as an intermediary or agent to sublicense or supply the Work to a Restricted Entity for the purpose of circumventing Section 3(a).
- **(d) Statutory Rights and Technical Reservation Boundary.**
  - This License does not limit, diminish, or waive non-waivable statutory exceptions under applicable law (such as mandatory scientific text-and-data-mining exceptions or statutory fair use), nor does it assert that non-memorized statistical model weights automatically constitute copyright derivative works.
  - Copyright owners may separately deploy standard machine-readable technical reservations (such as crawling-control notices, TDM reservation notices, or protocol-level headers) or separate restricted-access agreements on self-hosted domains, distribution portals, or accompanying metadata.

### 4. No Trademark License

This License does not grant permission to use the trade names, trademarks, service marks, or product names of any Contributor, except as needed for reasonable and customary attribution and notice retention under Section 5.

### 5. Distribution Conditions, CMI Protection, and Contributions

- **(a) Distribution, Derivative Works, and CMI Protection.** You may distribute the Work or its derivative works in source or object form—or process it in a data pipeline—only if all three conditions are met:
  1. **Provide this License**: Give every recipient a complete copy of this License.
  2. **Keep notices and CMI intact**: Retain all original copyright, patent, trademark, attribution, disclaimer notices, and Copyright Management Information (CMI, including `17 U.S.C. §1202(c)`). Whether distributing or not, never intentionally remove, strip, obscure, or alter CMI (including `SPDX-License-Identifier` headers and license metadata) in any web scraping, dataset ingestion, corpus cleaning, synthetic-data generation, model training, or distillation pipeline.
  3. **Preserve reciprocity; no bypass relicensing**: The Work itself, and the part of any derivative work containing copyrightable elements of the Work, remains subject to Section 3(a) and may not be relicensed or transferred to circumvent Section 3(a) for a Restricted Entity.
  - Any purported sublicense or transfer of rights to a Restricted Entity is void.
- **(b) Submission of Contributions.** Unless You explicitly state otherwise in writing when submitting, any Contribution intentionally submitted to the copyright owner or an authorized maintainer for inclusion in the Work is licensed under this License, with no additional terms.

### 6. Disclaimer of Warranty and Limitation of Liability

TO THE MAXIMUM EXTENT PERMITTED BY APPLICABLE LAW, THE WORK IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE, AND NONINFRINGEMENT. TO THE MAXIMUM EXTENT PERMITTED BY APPLICABLE LAW, IN NO EVENT SHALL ANY CONTRIBUTOR BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES ARISING IN ANY WAY OUT OF THE USE OF OR INABILITY TO USE THE WORK, WHETHER IN CONTRACT, TORT, OR OTHERWISE, EXCEPT FOR PERSONAL INJURY, PROPERTY DAMAGE CAUSED BY WILLFUL MISCONDUCT OR GROSS NEGLIGENCE, OR ANY OTHER LIABILITY THAT CANNOT BE EXCLUDED OR LIMITED UNDER APPLICABLE LAW.

### 7. Termination, Cure, and Severability

- **(a) Written Notice, Cure Period, and Suspension Clock.** If a non-Restricted Entity breaches Section 3(c) or Section 5 (including intentional CMI stripping), an affected copyright owner or Contributor may deliver written notice by email or registered mail (or, where no valid direct contact exists, via a public issue or pull request in the repository):
  1. **Good-faith self-cure**: Solely for an inadvertent, good-faith breach cured before receiving written notice (capped at once per **rolling 12-month** period, with unauthorized copies deleted or discontinued), self-cure does not spend the first-time cure right below.
  2. **First-time 30-day cure period**: If a first breach is cured within **30 calendar days** of receiving written notice, rights stay continuously active with no gap or retroactive termination, and the first-time cure right is spent. If uncured upon expiration of day 30, rights terminate permanently and automatically.
  3. **Repeat breach**: Any subsequent breach after the first-time cure right is spent—or a second independent breach notice received during an active 30-day cure period—terminates rights permanently and immediately upon receipt of written notice.
  4. **Cure clock keeps running during suspension**: If You become a Restricted Entity during a 30-day cure period, Your rights suspend immediately under Section 3(a). **However, the 30-day cure period continues to run without tolling, pause, extension, reset, or deemed cure.** Regardless of whether You later lift the Public Research Restriction or finish the 30-day restoration window, an uncured independent breach still permanently terminates rights at day 30, and lifting a restriction never revives rights permanently terminated under this Section.
- **(b) Downstream Protection.** Termination of any party's rights under this License does not affect downstream recipients who previously lawfully received the Work and continue to comply with this License.
- **(c) Severability.** If any provision is held invalid or unenforceable by a court of competent jurisdiction, it is narrowed to the maximum extent permitted by law to give effect to its intent, and all remaining provisions remain in full force. However, invalidity of any provision may never be construed to grant, expand, or preserve any license under Sections 1 or 2 to a Restricted Entity.

### 8. Language and Interpretation

This License is written in both Chinese and English, and both versions have equal legal force. If the two versions conflict or are ambiguous: for exceptions in Sections 3(b) through 3(d), the version that most fully protects good-faith independent third parties and ordinary commercial distribution prevails; for Section 3(a) or any other provision (including Section 0 Definitions, Sections 1–2, and Sections 4–7), the version that most fully gives effect to the research reciprocity condition and core structure of this License prevails.
