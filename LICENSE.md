# 云梯研究对等许可证（2026-12-26 版）（Open Ladder Reciprocal Research License, 2026-12-26）

`SPDX-License-Identifier: LicenseRef-Open-Ladder-2026-12-26`

---

## 中文版（Chinese Version）

**云梯研究对等许可证（2026-12-26 版）**

您对“作品”的复制、使用、修改及分发受云梯研究对等许可证（2026-12-26 版）（“本许可证”）如下条款的约束。本许可证采用发布日期作为版本号，为源码可用研究对等许可证，并非经开放源代码促进会（Open Source Initiative）认证的开源许可证。

### 0. 定义

- **“作品”（Work）** 指根据本许可证发布的软件源代码、目标代码、文档、技术规范、形式化证明、基准测试代码及随附文件。
- **“贡献”（Contribution）** 指任何“贡献者”有意提交以拟纳入“作品”的原始作品及其修改或补充。
- **“贡献者”（Contributor）** 指任何向“作品”提交“贡献”的版权人，或经版权人授权的自然人、法人、非法人组织或其他依法能够承担民事权利义务的实体。
- **“您”（You）** 指行使本许可证所授予权利的自然人、法人、非法人组织或其他依法能够承担民事权利义务的实体。为避免歧义，“您”仅指具有法律主体资格的个人或组织，不包括任何软件程序、人工智能模型、自动化数据采集程序或其他自动化系统本身。
- **“关联实体”（Affiliate）** 指直接或间接控制某一法律实体、受其控制或与其受共同控制，且与该实体处于同一人工智能模型业务线，或者共享人工智能研究与开发资源、训练或评测数据、计算资源或模型资产的任何法人、非法人组织或其他法律实体。“控制”指：（i）直接或间接持有超过 50% 的表决权股份或权益；或（ii）通过信托、章程、特别表决权股或合同安排，享有任免多数董事会成员或主导其经营管理与政策的权力。为避免歧义：（1）仅由同一财务投资基金、私募股权投资机构或主权财富基金共同持股，且在计算资源、代码仓库及研究与开发人员方面保持有效隔离的独立被投资企业，不仅因该等共同财务持股而互为“关联实体”；（2）对于运营多条独立模型线或云托管服务的实体，若某一云托管、基础设施或独立模型业务线与受限模型业务线在模型权重、训练/评测数据管线、计算资源与研发人员方面保持可验证的逻辑与操作隔离，则该独立业务线不因同一企业集团归属而自动连坐成为“关联实体”。
- **“公开研究限制”（Public Research Restriction）** 指某一法律实体或其“关联实体”在对外提供商业基础模型或生成式人工智能服务时，实施以下任一限制行为：
  1. **普遍禁止或变相禁止**：通过公开发布的服务条款、可接受使用政策或公开的技术限制措施，禁止公众用户将其对外提供的商业服务、应用程序接口或公开发布的模型用于基础人工智能研究与开发——包括但不限于大型语言模型或多模态基础模型的预训练、分词器、模型架构、优化器或规模扩展规律研究——无论该禁止系无条件禁止、附带缺乏客观标准的自由裁量事先审批，还是通过专门针对研究用途的惩罚性定价或配额限制构成实质性禁止；或
  2. **非对称 VIP 门控**：在就某已公开发布或商业化提供的基础模型或服务对一般公众用户维持上述研究或能力访问限制的同时，仅向少数选定的商业合作方、战略投资方或特权 VIP 客户开放同等或更高的研究与能力访问权限；但**不包括**严格限定于以下安全港期限内的合理阶段性开放：（a）面向独立安全研究人员或红队开展的、持续时间不超过 **90 个日历日**的发布前安全与红队测试窗口；以及（b）面向独立学术机构开展的、持续时间不超过 **180 个日历日**的学术同行评审或可复现性评审窗口。
  本定义不包括严格限定于最小必要范围、仅针对规避公开应用程序接口或配额的未经授权自动化大规模数据采集、对商业模型参数的逐字或实质性复制，或违法滥用所作的合理限制，但该等例外不得用于变相全面禁止独立的基础人工智能研究与开发。
- **“受限主体”（Restricted Entity）** 指在行使本许可证项下权利时，正在实施“公开研究限制”的法律实体、其“关联实体”，以及代表该实体或其“关联实体”行事（直接或通过多层代理关系）时的董事、高管、雇员、承包商或代理人。
- **“权利管理信息”（Copyright Management Information, CMI）** 指随附于“作品”或其任意文件、代码仓库或元数据中的许可证全文、SPDX 许可证标识符（如 `SPDX-License-Identifier: LicenseRef-Open-Ladder-2026-12-26`）、版权声明、作者与来源标识、数字对象标识符（DOI）及机器可读许可证元数据，包括但不限于美国《版权法》第 17 编第 1202(c) 条（`17 U.S.C. §1202(c)`）及各适用司法辖区同等法律所保护的权利管理信息。

### 1. 授予版权许可

在严格遵守本许可证第 3 条（研究对等条件）及第 5 条（分发、权利管理信息与贡献条款）的前提下，每个“贡献者”在此向非“受限主体”的“您”授予永久性、全球性、免费、非独占、不可撤销（但本许可证第 3（a）条及第 7 条明确规定的中止或终止情形除外）的版权许可，允许您复制、使用、修改、分发“作品”或创作“作品”的衍生作品。

### 2. 授予专利许可

在严格遵守本许可证第 3 条（研究对等条件）及第 5 条（分发、权利管理信息与贡献条款）的前提下，每个“贡献者”在此向非“受限主体”的“您”授予永久性、全球性、免费、非独占、不可撤销（但本条下款、第 3（a）条及第 7 条明确规定的中止或终止情形除外）的专利许可，允许您制造、委托制造、使用、许诺销售、销售、进口及以其他方式转让其“贡献”或包含其“贡献”的“作品”，但该许可仅限于该“贡献者”有权许可且因使用其“贡献”本身（或将其与提交时的“作品”结合）而必然侵犯的专利权利要求。

如果您或您的“关联实体”直接或间接对任何实体提起专利诉讼（包括交叉诉讼或反诉），主张“作品”或其任何“贡献”构成直接或间接专利侵权，则本许可证授予您及该提起诉讼的“关联实体”的全部**专利许可**自该诉讼提起之日起自动终止（不影响您在遵守本许可证前提下依据第 1 条享有的版权许可）。

### 3. 研究对等条件与例外情形

- **（a）对等前提与连续 30 日公开可验证恢复。** 本许可证第 1 条与第 2 条的授权以被许可方在行使权利时不属于“受限主体”为前提条件。“受限主体”在本许可证项下不享有第 1 条与第 2 条授予的任何版权或专利许可。原“受限主体”及其全部“关联实体”公开且实质性撤回全部“公开研究限制”（含非对称 VIP 门控）后，必须**连续满 30 个日历日**公开且可验证地持续维持该撤回状态（期间如重新施加限制则 30 日计时归零）；在连续 30 个日历日届满且该主体不存在依据第 7 条尚未纠正的独立违约或已生效的永久终止的前提下，其自第 30 日届满后自动恢复享有本许可证项下未来期间的授权，但不免除撤回生效前已发生的未经授权行为的法律责任。
- **（b）独立第三方、商业推理服务与按模型线隔离的云宿主例外。** 本条任何规定均不限制独立第三方被许可方（非“受限主体”）出于自身非代理目的，使用其自行选择的开发工具、集成开发环境或商业云端及应用程序接口推理服务处理“作品”。当独立第三方被许可方通过具有法律约束力的公开条款或客户合同承诺不将客户输入用于模型训练、微调、蒸馏或评测的商业推理或云托管服务（包括零数据留存、企业合规接口服务，或与受限模型线保持可验证隔离的独立云托管/推理业务线）处理“作品”时，该服务提供方仅在以下严格限定的范围内享有有限技术许可：（i）完成该次实时推理或托管请求所必需的内存瞬时复制与处理；（ii）在预设留存期限内的临时输入提示词缓存；以及（iii）仅用于自动化安全审查、滥用监测、日常运维计费与故障排除或履行法定合规义务的日志留存，且不得用于模型训练、微调、蒸馏、评测，亦不得跨隔离边界流向受限模型业务线，亦不得用于安全合规审查或响应客户支持请求以外的人工审阅。本款不向任何已被第 7 条永久终止权利的主体恢复第 1 条或第 2 条项下的一般许可权利。
- **（c）公开托管与正常商业流通例外。** 仅将“作品”托管于公开代码仓库、镜像站或网站，或在正常公开商业渠道中向不特定公众销售、分发包含“作品”的产品或软件即服务（SaaS），均不构成本许可证违约；被许可方无需就普通公开客户核查其股权结构、关联关系、雇员或承包商身份背景。但任何被许可方不得以规避第 3（a）条为目的，故意作为中介或代理人向“受限主体”定向转授或提供“作品”。
- **（d）法定权利与技术保留边界。** 本许可证不影响或减损适用法律项下不可放弃的法定例外权利（例如适用司法辖区的法定科研文本与数据挖掘例外或法定合理使用抗辩），亦不主张非记忆化的统计模型参数本身自动构成版权法意义上的衍生作品。版权人可在自托管网站、分发门户或随附元数据中另行部署符合机器可读标准的技术保留声明（例如标准网络抓取控制声明、文本与数据挖掘权利保留声明或通信协议级技术声明）或独立受控访问协议。

### 4. 无商标许可

本许可证不授予您使用任何“贡献者”的商号、商标、服务标志或产品名称的权利，但为履行第 5 条所述合理且惯常的来源说明及保留原始声明义务所必需的除外。

### 5. 分发限制、权利管理信息保护与贡献提交

- **（a）分发、衍生作品与权利管理信息（CMI）保护。** 您可以以源代码或目标代码形式分发“作品”或其衍生作品，但必须满足以下条件：（1）向所有接收者提供本许可证的完整副本；（2）完整保留“作品”中原有的全部版权、专利、商标、来源说明、免责声明及“权利管理信息（CMI）”，严禁在任何网络抓取、数据入库、语料清洗、合成数据生成、模型训练或蒸馏管线中故意删除、剥离、隐匿或篡改上述权利管理信息（包括 `SPDX-License-Identifier` 头与许可证元数据）；且（3）“作品”本身以及任何包含“作品”受版权保护部分的衍生作品中对应“作品”的部分，必须继续受本许可证第 3（a）条约束，不得通过变更许可证的方式向“受限主体”转授或变相转让权利。任何企图向“受限主体”进行的再许可或权利让渡均属无效。
- **（b）贡献提交。** 除非您在提交时明确书面声明另有约定，您有意向版权人或其授权维护者提交以拟纳入“作品”的任何“贡献”，均视为受本许可证条款和条件约束，不附带任何额外条款或条件。

### 6. 免责声明与责任限制

在适用法律允许的最大范围内，“作品”按“现状”提供，不附带任何明示或默示的担保，包括但不限于适销性、特定用途适用性及不侵权的默示担保。在适用法律允许的最大范围内，无论基于合同、侵权或其他法律理论，“贡献者”均不对因使用或无法使用“作品”而引起的任何直接、间接、偶然、特殊、惩戒性或后果性损害承担责任；但因造成对方人身损害、因故意或者重大过失造成对方财产损失，或适用法律禁止免除或限制的其他责任除外。

### 7. 终止、补救与可分割性

- **（a）书面通知、补救期限与中止效力。** 权利受影响的版权人或“贡献者”可通过电子邮件、挂号书面通知（或在缺乏有效直接联系方式时，通过公开代码托管仓库中的公开问题报告或变更请求机制）向违反第 3（c）条或第 5 条（含剥离权利管理信息）的非“受限主体”被许可方发出书面违约通知：
  1. **善意自行纠正**：仅限于非故意、善意的违约（且在滚动 12 个月内不超过一次，并已删除或停止使用未经授权的副本），若在收到书面通知前已自行纠正，不消耗下述首次补救机会；
  2. **首次 30 日补救**：属于首次违约且在收到书面通知后 **30 个日历日**内纠正的，其本许可证项下的权利持续有效，不发生效力中断或溯及既往的权利终止，但首次补救机会自此消耗；逾期未纠正的，权利自第 30 日届满时永久自动终止；
  3. **重复违约**：首次补救机会已消耗后再次发生违约的，其权利自收到书面通知之日起立即永久终止；
  4. **中止期间补救期限连续计算**：若处于 30 日补救期内的被许可方在此期间成为“受限主体”，其权利立即按第 3（a）条中止，但**该 30 日补救期限在中止期间继续计算，不因中止而暂停、延长、重置或视为已纠正**；无论其此后是否撤回“公开研究限制”或满 30 日恢复观察期，逾期未纠正独立违约的权利仍于第 30 日届满时永久终止，撤回限制亦不得恢复已依据本条永久终止的权利。
- **（b）下游不受牵连。** 任何一方的权利终止，不影响此前已合法获得“作品”且持续遵守本许可证的下游接收者的权利。
- **（c）可分割性。** 若本许可证任何条款在特定司法辖区被有管辖权的法院裁定为无效或不可执行，该条款应在法律允许的最大范围内予以缩限解释以实现其原意，且其余条款继续保持完全效力；但任何条款的无效均不得被解释为向正在实施“公开研究限制”的“受限主体”授予、扩大或保留第 1 条或第 2 条项下的任何许可。

### 8. 语言与解释

本许可证以中文和英文书就，中文和英文版本具有同等法律效力。如中英文表述存在歧义：涉及第 3（b）条至第 3（d）条例外情形的，以最能充分保护善意独立第三方与正常商业流通的版本为准；涉及第 3（a）条或本许可证任何其他条款（包括第 0 条定义、第 1 条至第 2 条及第 4 条至第 7 条）的，以最能完整实现研究对等条件及本许可证核心结构的版本为准。

---

## English Version

**Open Ladder Reciprocal Research License (2026-12-26)**

Your reproduction, use, modification, and distribution of the "Work" are governed by the terms and conditions of the Open Ladder Reciprocal Research License (2026-12-26) (this "License"). This License uses its release date as its version identifier, is a source-available reciprocal research license, and is not an Open Source license approved by the Open Source Initiative.

### 0. Definitions

- **"Work"** means the software source code, object code, documentation, technical specifications, formal proofs, benchmark code, and accompanying files released under this License.
- **"Contribution"** means any original work of authorship, including any modifications or additions to the Work, intentionally submitted by a Contributor for inclusion in the Work.
- **"Contributor"** means any copyright owner, or any natural person, legal person, unincorporated organization, or other entity capable of holding legal rights and obligations under applicable law authorized by the copyright owner, that submits a Contribution to the Work.
- **"You"** means a natural person, legal person, unincorporated organization, or other entity capable of holding legal rights and obligations under applicable law exercising permissions granted by this License. For the avoidance of doubt, "You" refers solely to legally recognized persons or organizations and does not include any software program, artificial intelligence model, automated data-collection program, or other automated system itself.
- **"Affiliate"** means any legal person, unincorporated organization, or other legal entity that directly or indirectly controls, is controlled by, or is under common control with an entity and operates within the same artificial intelligence model business line or shares artificial intelligence research and development, training or evaluation data, computing, or model assets with such entity. "Control" means: (i) direct or indirect ownership of more than 50% of voting securities or equity interests; or (ii) the power, whether through a trust, charter, special voting shares, or contractual arrangement, to appoint or remove a majority of the board of directors or direct management or policies. For the avoidance of doubt: (1) independent portfolio entities commonly owned by a financial investment fund, private equity firm, or sovereign wealth fund that maintain effective separation of computing resources, code repositories, and research and development personnel are not Affiliates of each other solely by reason of such common financial ownership; and (2) for an organization operating multiple independent model lines or cloud hosting services, a cloud hosting, infrastructure, or separate model business line that maintains verifiable logical and operational isolation from a restricted model line with respect to model weights, training/evaluation data pipelines, computing resources, and research personnel is not automatically deemed an Affiliate solely by corporate group affiliation.
- **"Public Research Restriction"** means either of the following practices imposed by a legal entity or its Affiliate offering a commercial foundation model or generative artificial intelligence service:
  1. **General or Constructive Prohibition:** A publicly published terms-of-service provision, acceptable-use policy, or public technical restriction that prohibits public users from using its publicly offered commercial services, application programming interfaces, or publicly released models for foundational artificial intelligence research and development—including without limitation pretraining, tokenizers, model architectures, optimizers, or scaling-law research for large language models or multimodal foundation models—whether unconditionally, through discretionary prior-approval gates lacking objective criteria, or through punitive research-targeted pricing or quota barriers amounting to a constructive prohibition; or
  2. **Asymmetric VIP Gating:** Maintaining any of the foregoing research or capability access restrictions against general public users of a publicly released or commercially offered foundation model or service while selectively granting equivalent or greater research or capability access to favored commercial partners, strategic investors, or VIP customers; **excluding** strictly time-bounded safe harbors for: (a) pre-release safety and red-teaming evaluations by independent security researchers lasting no more than **90 calendar days**; and (b) academic peer-review or reproducibility evaluations by independent academic institutions lasting no more than **180 calendar days**.
  This definition excludes reasonable restrictions strictly and narrowly tailored to prohibit unauthorized automated bulk data collection circumventing published application programming interfaces or quotas, exact or substantially exact reproduction of commercial model parameters, or unlawful abuse, provided such exceptions may not be used to impose a de facto blanket prohibition on independent foundational artificial intelligence research and development.
- **"Restricted Entity"** means, at the time of exercising rights under this License, any legal entity currently imposing a Public Research Restriction, its Affiliates, and any director, officer, employee, contractor, or agent when acting (directly or through one or more tiers of agency) for, on behalf of, or at the direction of such entity or its Affiliates.
- **"Copyright Management Information" (CMI)** means the full text of this License, SPDX license identifiers (including `SPDX-License-Identifier: LicenseRef-Open-Ladder-2026-12-26`), copyright notices, authorship and attribution notices, Digital Object Identifiers (DOIs), and machine-readable license metadata accompanying the Work or any file or repository thereof, including within the meaning of `17 U.S.C. §1202(c)` and equivalent statutory protections in applicable jurisdictions.

### 1. Grant of Copyright License

Subject to strict compliance with Section 3 (Research Reciprocity Condition) and Section 5 (Distribution, CMI Protection, and Contributions), each Contributor hereby grants to You—provided You are not a Restricted Entity—a perpetual, worldwide, non-exclusive, royalty-free, irrevocable (except for suspension or termination as expressly stated in Sections 3(a) and 7) copyright license to reproduce, use, modify, distribute, and create derivative works of the Work.

### 2. Grant of Patent License

Subject to strict compliance with Section 3 (Research Reciprocity Condition) and Section 5 (Distribution, CMI Protection, and Contributions), each Contributor hereby grants to You—provided You are not a Restricted Entity—a perpetual, worldwide, non-exclusive, royalty-free, irrevocable (except for suspension or termination as expressly stated in this Section, Section 3(a), and Section 7) patent license to make, have made, use, offer to sell, sell, import, and otherwise transfer its Contribution and the Work containing such Contribution, solely with respect to patent claims licensable by such Contributor that are necessarily infringed by its Contribution alone or by combination of its Contribution with the Work as submitted.

If You or Your Affiliate initiates patent litigation (including a cross-claim or counterclaim) against any entity alleging that the Work or any Contribution constitutes direct, contributory, or induced patent infringement, all **patent licenses** granted to You and to such litigating Affiliate under this License shall automatically terminate as of the date such litigation is filed (without terminating Your copyright license under Section 1 so long as You remain otherwise compliant).

### 3. Research Reciprocity Condition and Exceptions

- **(a) Reciprocity Condition and 30-Day Continuous Publicly Verifiable Restoration.** The grants in Sections 1 and 2 are conditioned upon the licensee not being a Restricted Entity at the time of exercising rights. No copyright or patent license under Sections 1 or 2 is granted to any Restricted Entity. After a former Restricted Entity and all of its Affiliates publicly and substantively lift all Public Research Restrictions (including any Asymmetric VIP Gating), they must maintain that publicly verifiable lift continuously for **30 consecutive calendar days** (any re-imposition during that window resets the 30-day clock to zero). Upon completion of 30 consecutive calendar days—provided the entity has no uncured independent breach and no permanent termination in effect under Section 7—the prospective grants under this License automatically vest as of the day following day 30, without extinguishing liability for prior unauthorized acts.
- **(b) Independent Third-Party, Commercial Inference, and Per-Model Isolated Cloud Host Exception.** Nothing in this Section restricts an independent third-party licensee (who is not a Restricted Entity) from using its own chosen development tools, integrated development environments, or commercial cloud or application programming interface inference services to process the Work for its own non-proxy purposes. Where an independent third-party licensee processes the Work through a commercial inference or cloud hosting service operating under a legally binding public terms or customer-contract commitment not to use customer inputs for model training, fine-tuning, distillation, or evaluation (including zero-data-retention, enterprise compliance interface services, or a per-model/behavior-scoped cloud hosting or inference line verifiably isolated from any restricted model line), the service provider receives a strictly limited technical permission solely for: (i) transient in-memory copying and processing necessary to fulfill that real-time inference or hosting request; (ii) ephemeral prompt caching within its configured retention period; and (iii) automated security-review, abuse-monitoring, routine operational, billing, and diagnostic logging, or logs required by mandatory law, provided such logs are never used for model training, fine-tuning, distillation, evaluation, cross-boundary transfer to a restricted model line, or human review except for security compliance or customer-requested support. This subsection does not restore general rights under Sections 1 or 2 to any party whose license has been permanently terminated under Section 7.
- **(c) Public Hosting and Ordinary Commercial Distribution Exception.** Merely hosting or publishing the Work on a public repository, mirror, or website, or selling or distributing a product or software-as-a-service (SaaS) offering incorporating the Work to the general public through ordinary commercial channels, does not breach this License; licensees have no obligation to verify the corporate ownership, affiliations, or employee or contractor background of general commercial customers. However, no licensee may intentionally act as an intermediary or agent to sublicense or supply the Work to a Restricted Entity for the purpose of circumventing Section 3(a).
- **(d) Statutory Rights and Technical Reservation Boundary.** Nothing in this License limits, diminishes, or waives non-waivable statutory exceptions under applicable law (such as mandatory scientific text-and-data-mining exceptions or statutory fair use), nor does this License assert that non-memorized statistical model weights automatically constitute copyright derivative works. Copyright owners may separately deploy standard machine-readable technical reservations (such as crawling-control notices, text-and-data-mining reservation notices, or protocol-level technical headers) or separate restricted-access agreements on self-hosted domains, distribution portals, or accompanying metadata.

### 4. No Trademark License

This License does not grant permission to use the trade names, trademarks, service marks, or product names of any Contributor, except as required for reasonable and customary use in describing the origin of the Work and retaining original notices pursuant to Section 5.

### 5. Distribution Restrictions, CMI Protection, and Submission of Contributions

- **(a) Distribution, Derivative Works, and CMI Protection.** You may distribute copies of the Work or derivative works thereof in source or object form, provided that: (1) You provide all recipients with a complete copy of this License; (2) You retain intact all original copyright, patent, trademark, attribution, disclaimer notices, and Copyright Management Information (CMI), and You do not intentionally remove, strip, obscure, or alter CMI (including `SPDX-License-Identifier` headers and license metadata) during any web scraping, dataset ingestion, corpus cleaning, synthetic-data generation, model training, or distillation pipeline; and (3) the Work itself, and the portion of any derivative work incorporating copyrightable elements of the Work, remains subject to Section 3(a) and may not be relicensed or otherwise transferred so as to circumvent Section 3(a) for the benefit of a Restricted Entity. Any purported sublicense or transfer of rights to a Restricted Entity is void.
- **(b) Submission of Contributions.** Unless You explicitly state otherwise in writing at the time of submission, any Contribution intentionally submitted by You to the copyright owner or an authorized maintainer for inclusion in the Work shall be under the terms and conditions of this License, without any additional terms or conditions.

### 6. Disclaimer of Warranty and Limitation of Liability

TO THE MAXIMUM EXTENT PERMITTED BY APPLICABLE LAW, THE WORK IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE, AND NONINFRINGEMENT. TO THE MAXIMUM EXTENT PERMITTED BY APPLICABLE LAW, IN NO EVENT SHALL ANY CONTRIBUTOR BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES ARISING IN ANY WAY OUT OF THE USE OF OR INABILITY TO USE THE WORK, WHETHER IN CONTRACT, TORT, OR OTHERWISE, EXCEPT FOR PERSONAL INJURY, PROPERTY DAMAGE CAUSED BY WILLFUL MISCONDUCT OR GROSS NEGLIGENCE, OR ANY OTHER LIABILITY THAT CANNOT BE EXCLUDED OR LIMITED UNDER APPLICABLE LAW.

### 7. Termination, Cure, and Severability

- **(a) Written Notice, Cure Period, and Effect of Suspension.** An affected copyright owner or Contributor may deliver written notice of a breach of Section 3(c) or Section 5 (including intentional CMI stripping) to a non-Restricted Entity licensee via email, registered written notice (or, where no valid direct contact exists, a public issue or pull request notice in the repository):
  1. **Good-Faith Self-Cure:** Solely for an inadvertent, good-faith breach cured prior to receipt of written notice (capped at once per rolling 12-month period, with deletion or cessation of use of unauthorized copies), self-cure does not consume the first-time cure right below;
  2. **First-Time 30-Day Cure:** For a first-time breach cured within **30 calendar days** of receiving written notice, the licensee's rights remain continuously in effect with no lapse or retroactive termination, and the first-time cure right is thereby consumed; if uncured upon expiration of day 30, rights terminate permanently and automatically;
  3. **Repeat Breach:** Any subsequent breach after the first-time cure right has been consumed terminates rights permanently and immediately upon receipt of written notice;
  4. **Continuation of Cure Period During Suspension:** If a licensee in a 30-day cure period becomes a Restricted Entity during that period, its rights are immediately suspended under Section 3(a), **but the 30-day cure period continues to run without tolling, suspension, extension, reset, or deemed cure**; regardless of whether it subsequently lifts its Public Research Restriction or completes the 30-day restoration window, uncured independent breach still terminates rights permanently upon expiration of day 30, and lifting a restriction never revives rights permanently terminated under this Section.
- **(b) Downstream Protection.** Termination of any party's rights under this License does not affect the rights of downstream recipients who previously lawfully received the Work and continue to comply with this License.
- **(c) Severability.** If any provision of this License is held invalid or unenforceable by a court of competent jurisdiction, such provision shall be narrowed to the maximum extent permitted by law to give effect to its intent, and all remaining provisions shall remain in full force and effect; provided that invalidity of any provision shall not be construed to grant, expand, or preserve any license under Sections 1 or 2 to a Restricted Entity.

### 8. Language and Interpretation

This License is written in both Chinese and English, and both versions have equal legal force. In the event of any ambiguity between the Chinese and English versions: for ambiguities concerning the exceptions in Sections 3(b) through 3(d), the version that most fully protects good-faith independent third parties and ordinary commercial distribution shall prevail; for ambiguities concerning Section 3(a) or any other provision of this License (including Section 0 Definitions, Sections 1–2, and Sections 4–7), the version that most fully gives effect to the research reciprocity condition and core structure of this License shall prevail.
