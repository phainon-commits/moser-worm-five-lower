import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0735
def c25951 : Cut := ⟨25951,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f25951 : AnnotatedLeaf := [⟨⟨2150696307893789,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨9513536582945653,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩,⟨⟨12629909927092566,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5379846632181493,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23668115448129746,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18715489139684685,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t25951 : CornerProof.Search := .done
theorem check25951 : FifthStrict.CornerKernel.rawCheck f25951 t25951 c25951.box = true := by decide +kernel
theorem area25951 : StrictCut c25951 := physical c25951 f25951 t25951 check25951
def c25972 : Cut := ⟨25972,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f25972 : AnnotatedLeaf := [⟨⟨1618133261287320,[2, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8461653965391720,[0, 6, 2, 1, 8, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5782922052988728,[0, 2, 7, 1, 8, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2608539168758380,[0, 6, 2, 7, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21071372154875198,[0, 6, 2, 7, 1, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32514973434626587,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t25972 : CornerProof.Search := .done
theorem check25972 : FifthStrict.CornerKernel.rawCheck f25972 t25972 c25972.box = true := by decide +kernel
theorem area25972 : StrictCut c25972 := physical c25972 f25972 t25972 check25972
def c25998 : Cut := ⟨25998,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f25998 : AnnotatedLeaf := [⟨⟨7405176273276967,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1850015388298640,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16467373991070566,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21017025626790702,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9048887166965318,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16269115591525740,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t25998 : CornerProof.Search := .done
theorem check25998 : FifthStrict.CornerKernel.rawCheck f25998 t25998 c25998.box = true := by decide +kernel
theorem area25998 : StrictCut c25998 := physical c25998 f25998 t25998 check25998
def c26016 : Cut := ⟨26016,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,10611356628042660),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4759469388399738,-4079545190056918),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f26016 : AnnotatedLeaf := [⟨⟨7405176273276967,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1850015388298640,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16467373991070566,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21017025626790702,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9048887166965318,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16269115591525740,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t26016 : CornerProof.Search := .done
theorem check26016 : FifthStrict.CornerKernel.rawCheck f26016 t26016 c26016.box = true := by decide +kernel
theorem area26016 : StrictCut c26016 := physical c26016 f26016 t26016 check26016
def c26080 : Cut := ⟨26080,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(4759469388399736,5439393586742556),(-9687242798473938,-9149062643003164),(-1359848396685640,-679924198342820),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f26080 : AnnotatedLeaf := [⟨⟨3613190927430442,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨996330336756858,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3768285819340233,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6065185688500285,[6, 2, 10, 1, 3, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨19498645010815677,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨38115956255084438,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26080 : CornerProof.Search := .done
theorem check26080 : FifthStrict.CornerKernel.rawCheck f26080 t26080 c26080.box = true := by decide +kernel
theorem area26080 : StrictCut c26080 := physical c26080 f26080 t26080 check26080
def c26186 : Cut := ⟨26186,[(56593902016227524,66026219018932111),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6535251962054829,-4305441243766195),(-1019886297514230,-679924198342820),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f26186 : AnnotatedLeaf := [⟨⟨22441638416220111,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4777571318871576,[0, 9, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6883153736232506,[0, 8, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26178364234350831,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨585219641089109,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11191646691163800,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26186 : CornerProof.Search := .done
theorem check26186 : FifthStrict.CornerKernel.rawCheck f26186 t26186 c26186.box = true := by decide +kernel
theorem area26186 : StrictCut c26186 := physical c26186 f26186 t26186 check26186
def c26189 : Cut := ⟨26189,[(56593902016227524,66026219018932111),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6443250987715023,-4305441243766195),(-1019886297514230,-679924198342820),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f26189 : AnnotatedLeaf := [⟨⟨22441638416220111,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4777571318871576,[0, 9, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6883153736232506,[0, 8, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26178364234350831,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨585219641089109,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11191646691163800,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26189 : CornerProof.Search := .done
theorem check26189 : FifthStrict.CornerKernel.rawCheck f26189 t26189 c26189.box = true := by decide +kernel
theorem area26189 : StrictCut c26189 := physical c26189 f26189 t26189 check26189
def c26278 : Cut := ⟨26278,[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-14486402500461683,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26278 : AnnotatedLeaf := [⟨⟨13479568197586295,[4, 9, 8, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11806804689115405,[4, 9, 8, 10, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9679122998168895,[4, 7, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13138389180418395,[4, 7, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1159746224613113,[4, 2, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22793962748025830,[4, 9, 2, 5, 10, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26278 : CornerProof.Search := .done
theorem check26278 : FifthStrict.CornerKernel.rawCheck f26278 t26278 c26278.box = true := by decide +kernel
theorem area26278 : StrictCut c26278 := physical c26278 f26278 t26278 check26278
def c26394 : Cut := ⟨26394,[(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-9518938776799475),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f26394 : AnnotatedLeaf := [⟨⟨6999574740961389,[4, 7, 0, 2, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨389748861627234,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23260483909274931,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨6301188216090149,[4, 7, 0, 2, 8, 10, 1, 6]⟩,.terminal⟩,⟨⟨11958819107073270,[4, 7, 0, 2, 8, 3, 1, 6]⟩,.terminal⟩,⟨⟨23147779202900960,[7, 0, 2, 8, 5, 10, 1, 6, 4]⟩,.terminal⟩]
def t26394 : CornerProof.Search := .done
theorem check26394 : FifthStrict.CornerKernel.rawCheck f26394 t26394 c26394.box = true := by decide +kernel
theorem area26394 : StrictCut c26394 := physical c26394 f26394 t26394 check26394
def c26396 : Cut := ⟨26396,[(4716158501352293,9432317002704587),(127336279536511924,137947636164554584),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-8159090380113836,-2719696793371279),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26396 : AnnotatedLeaf := [⟨⟨16384591488851221,[0, 9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12511465328950316,[0, 8, 3, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9510508650786585,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24496725753983022,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4320559863744073,[4, 0, 8, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨4833742951612714,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t26396 : CornerProof.Search := .done
theorem check26396 : FifthStrict.CornerKernel.rawCheck f26396 t26396 c26396.box = true := by decide +kernel
theorem area26396 : StrictCut c26396 := physical c26396 f26396 t26396 check26396
def c26397 : Cut := ⟨26397,[(4716158501352293,9432317002704587),(127336279536511924,137947636164554584),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26397 : AnnotatedLeaf := [⟨⟨17312832858306551,[0, 9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8071831724138616,[0, 8, 3, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7133897943391938,[0, 9, 2, 5, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2475139009281340,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23775719461876429,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13288173040933058,[0, 9, 8, 3, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t26397 : CornerProof.Search := .done
theorem check26397 : FifthStrict.CornerKernel.rawCheck f26397 t26397 c26397.box = true := by decide +kernel
theorem area26397 : StrictCut c26397 := physical c26397 f26397 t26397 check26397
def c26411 : Cut := ⟨26411,[(0,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(1076360310941548,3229080932824645)]⟩
def f26411 : AnnotatedLeaf := [⟨⟨18333198148649583,[0, 9, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17841996158275820,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1689616623432476,[0, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6632731180406229,[7, 0, 8, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6320567307052548,[0, 9, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21239484620111276,[0, 9, 8, 5, 3, 10, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t26411 : CornerProof.Search := .done
theorem check26411 : FifthStrict.CornerKernel.rawCheck f26411 t26411 c26411.box = true := by decide +kernel
theorem area26411 : StrictCut c26411 := physical c26411 f26411 t26411 check26411
def c26453 : Cut := ⟨26453,[(9432317002704587,18864634005409174),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f26453 : AnnotatedLeaf := [⟨⟨20029289455159559,[0, 9, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5899492349486614,[0, 9, 8, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6352513399171484,[0, 9, 8, 3, 1, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2851097563094329,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16895911815856387,[0, 9, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20029289455159559,[2, 1, 6, 4, 12, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t26453 : CornerProof.Search := .done
theorem check26453 : FifthStrict.CornerKernel.rawCheck f26453 t26453 c26453.box = true := by decide +kernel
theorem area26453 : StrictCut c26453 := physical c26453 f26453 t26453 check26453
def c26459 : Cut := ⟨26459,[(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26459 : AnnotatedLeaf := [⟨⟨2473937453849834,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9050939520409646,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5949516322484329,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24273621271769193,[4, 7, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9990263149907384,[2, 10, 1, 6, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20319316319507547,[0, 9, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t26459 : CornerProof.Search := .done
theorem check26459 : FifthStrict.CornerKernel.rawCheck f26459 t26459 c26459.box = true := by decide +kernel
theorem area26459 : StrictCut c26459 := physical c26459 f26459 t26459 check26459
def c26597 : Cut := ⟨26597,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-3229080932824647,-2152720621883098),(-3059658892542689,-2719696793371279),(-538180155470775,0)]⟩
def f26597 : AnnotatedLeaf := [⟨⟨8382478496908940,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨5525467386101710,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨12813454297236582,[12, 0, 9, 6, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2850869137670360,[12, 0, 9, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨24596160885703560,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨17889163834306782,[2, 7, 1, 8, 4, 12, 0, 6]⟩,(.rotate 5 .terminal)⟩]
def t26597 : CornerProof.Search := .done
theorem check26597 : FifthStrict.CornerKernel.rawCheck f26597 t26597 c26597.box = true := by decide +kernel
theorem area26597 : StrictCut c26597 := physical c26597 f26597 t26597 check26597
def c26619 : Cut := ⟨26619,[(58951981266903670,60131020892241743),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-9518938776799475,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f26619 : AnnotatedLeaf := [⟨⟨11073032685617967,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1449708071532216,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14647584313512639,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22504233118778602,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨15751083748154287,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6631952100332222,[2, 7, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t26619 : CornerProof.Search := .done
theorem check26619 : FifthStrict.CornerKernel.rawCheck f26619 t26619 c26619.box = true := by decide +kernel
theorem area26619 : StrictCut c26619 := physical c26619 f26619 t26619 check26619
def c26625 : Cut := ⟨26625,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-2152720621883098,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f26625 : AnnotatedLeaf := [⟨⟨15703417953631991,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17778924109777748,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1325080068455463,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3775585401507048,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14209728231048343,[2, 1, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨19264858273507339,[2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t26625 : CornerProof.Search := .done
theorem check26625 : FifthStrict.CornerKernel.rawCheck f26625 t26625 c26625.box = true := by decide +kernel
theorem area26625 : StrictCut c26625 := physical c26625 f26625 t26625 check26625
def c26627 : Cut := ⟨26627,[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f26627 : AnnotatedLeaf := [⟨⟨6606849749978350,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17626606138021461,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7704782229979476,[2, 10, 1, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨8959124364594801,[2, 7, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12694954070750235,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18465277484603611,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t26627 : CornerProof.Search := .done
theorem check26627 : FifthStrict.CornerKernel.rawCheck f26627 t26627 c26627.box = true := by decide +kernel
theorem area26627 : StrictCut c26627 := physical c26627 f26627 t26627 check26627
def cuts : List Cut := [c25951,c25972,c25998,c26016,c26080,c26186,c26189,c26278,c26394,c26396,c26397,c26411,c26453,c26459,c26597,c26619,c26625,c26627]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25951
  · exact area25972
  · exact area25998
  · exact area26016
  · exact area26080
  · exact area26186
  · exact area26189
  · exact area26278
  · exact area26394
  · exact area26396
  · exact area26397
  · exact area26411
  · exact area26453
  · exact area26459
  · exact area26597
  · exact area26619
  · exact area26625
  · exact area26627
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0735
