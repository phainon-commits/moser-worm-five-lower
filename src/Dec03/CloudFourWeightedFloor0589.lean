import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0589
def c34126 : Cut := ⟨34126,[(64847179393594037,66026219018932111),(84448713164839505,84890853024341283),(5305678314021330,7074237752028440),(16998104958570488,17168086008156193),(-8072702332061615,-7534522176590841),(7479166181771014,8159090380113834),(-10763603109415486,-10225422953944712),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f34126 : AnnotatedLeaf := [⟨⟨2381974235215368,[0, 9, 8, 2, 1, 3, 11, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1950290447931444,[0, 9, 2, 3, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42820312086439491,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24905017268341631,[0, 5, 3, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t34126 : CornerProof.Search := .done
def c34128 : Cut := ⟨34128,[(66026219018932111,67205258644270184),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,7139204082599604),(-10225422953944712,-9956332876209325),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f34128 : AnnotatedLeaf := [⟨⟨24472050254951030,[0, 5, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7346032833896484,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34456880242292862,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5782630706787558,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t34128 : CornerProof.Search := .done
def c34137 : Cut := ⟨34137,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]⟩
def f34137 : AnnotatedLeaf := [⟨⟨4265359067232767,[2, 3, 1, 8, 5, 10, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6138192287189885,[2, 7, 3, 1, 10, 0, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16658373325250385,[0, 6, 2, 12, 9, 1, 8, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨44995669358254897,[0, 11, 6, 2, 7, 1, 5, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t34137 : CornerProof.Search := .done
def c34142 : Cut := ⟨34142,[(68384298269608258,70742377520284405),(31834069884127981,33602629322135091),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-10763603109415486,-8910753047424986),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f34142 : AnnotatedLeaf := [⟨⟨11840249416947770,[4, 0, 9, 2, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26697558727002086,[4, 0, 9, 5, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨21104393514006650,[0, 5, 6, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12415392379971428,[4, 0, 5, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t34142 : CornerProof.Search := .done
def c34143 : Cut := ⟨34143,[(68384298269608258,70742377520284405),(33602629322135091,35371188760142201),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f34143 : AnnotatedLeaf := [⟨⟨12718198998590696,[5, 2, 1, 11, 7, 4, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30059015296739522,[4, 0, 9, 5, 6, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3765858631342659,[0, 5, 2, 10, 1, 7, 4]⟩,.terminal⟩,⟨⟨25514521111255057,[5, 6, 10, 1, 11, 7, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t34143 : CornerProof.Search := .done
def c34145 : Cut := ⟨34145,[(68384298269608258,70742377520284405),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-10494513031680099),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f34145 : AnnotatedLeaf := [⟨⟨24472050254951030,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7346032833896484,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34456880242292862,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5782630706787558,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t34145 : CornerProof.Search := .done
def c34153 : Cut := ⟨34153,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]⟩
def f34153 : AnnotatedLeaf := [⟨⟨4265359067232767,[2, 3, 1, 8, 5, 10, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6138192287189885,[2, 7, 3, 1, 10, 0, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16658373325250385,[0, 6, 2, 12, 9, 1, 8, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨44995669358254897,[0, 11, 6, 2, 7, 1, 5, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t34153 : CornerProof.Search := .done
def c34158 : Cut := ⟨34158,[(73100456770960552,75458536021636699),(346637649849393573,360786125353450453),(198078657056796327,212227132560853208),(21757574346970226,23117422743655865),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f34158 : AnnotatedLeaf := [⟨⟨7026728557383943,[0, 6, 2, 9, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨37500624932925352,[0, 2, 7, 3, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3569221812324840,[0, 6, 2, 7, 3, 5, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23961018735293799,[0, 6, 2, 7, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t34158 : CornerProof.Search := .done
def c34160 : Cut := ⟨34160,[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-16318180760227671,-15638256561884852),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f34160 : AnnotatedLeaf := [⟨⟨11840249416947770,[4, 0, 9, 2, 1, 11, 7]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26697558727002086,[4, 0, 9, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21104393514006650,[0, 5, 6, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12415392379971428,[4, 0, 5, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t34160 : CornerProof.Search := .done
def c34197 : Cut := ⟨34197,[(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f34197 : AnnotatedLeaf := [⟨⟨23393452580186654,[0, 9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3641524693982095,[0, 9, 2, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20140585219397306,[0, 9, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24882031544361878,[4, 7, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t34197 : CornerProof.Search := .done
def c34201 : Cut := ⟨34201,[(4716158501352293,5895198126690366),(126451999817508369,127336279536511924),(7074237752028440,8842797190035550),(-6119317785085377,-5439393586742557),(6996342021120065,7534522176590839),(-5439393586742557,-4079545190056918),(8610882487532388,9149062643003162),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]⟩
def f34201 : AnnotatedLeaf := [⟨⟨20980748807533059,[4, 7, 0, 9, 2, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨238670676181899,[4, 7, 0, 9, 2, 10, 1, 6]⟩,.terminal⟩,⟨⟨27888834687475471,[0, 9, 2, 8, 5, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨22949339866737505,[7, 0, 9, 2, 8, 5, 1, 11, 6, 4]⟩,.terminal⟩]
def t34201 : CornerProof.Search := .done
def c34245 : Cut := ⟨34245,[(14148475504056880,14737995316725916),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f34245 : AnnotatedLeaf := [⟨⟨17293371416506433,[4, 0, 9, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29878462528913725,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3693442190486422,[9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21192317902021354,[4, 7, 9, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t34245 : CornerProof.Search := .done
def c34249 : Cut := ⟨34249,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]⟩
def f34249 : AnnotatedLeaf := [⟨⟨15616271555756697,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10468754387366578,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28034065327107034,[4, 7, 0, 9, 2, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17938502767697625,[4, 0, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t34249 : CornerProof.Search := .done
def c34259 : Cut := ⟨34259,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f34259 : AnnotatedLeaf := [⟨⟨15546195545554812,[8, 5, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1665037491565380,[0, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32279530801570045,[0, 8, 5, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨22566830199237697,[2, 1, 6, 4, 12, 9]⟩,.terminal⟩]
def t34259 : CornerProof.Search := .done
def c34274 : Cut := ⟨34274,[(58362461454234633,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6458161865649292,-5381801554707744),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f34274 : AnnotatedLeaf := [⟨⟨18016007699672039,[4, 11, 2, 1, 7]⟩,.terminal⟩,⟨⟨14274855095309193,[4, 11, 5, 6, 1, 9, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨18751734541831327,[4, 11, 5, 6, 12, 1, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21014996701115376,[4, 0, 5, 6, 1, 7, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t34274 : CornerProof.Search := .done
def c34279 : Cut := ⟨34279,[(58951981266903670,61310060517579817),(155633230544625685,162707468296654125),(4421398595017775,5305678314021330),(-13598483966856393,-10878787173485114),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]⟩
def f34279 : AnnotatedLeaf := [⟨⟨1606419359391466,[2, 5, 10, 1, 6, 12, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨5686414801324729,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10860816513935212,[0, 9, 8, 5, 1, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨53903943363276527,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t34279 : CornerProof.Search := .done
def c34281 : Cut := ⟨34281,[(60131020892241743,61310060517579817),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-20397725950284588),(-7454420072754518,-6458161865649292),(-19037877553598949,-16318180760227671),(-10441138170336355,-8610882487532389),(-6119317785085377,-5439393586742557),(0,1520841094581044)]⟩
def f34281 : AnnotatedLeaf := [⟨⟨18016007699672039,[4, 11, 2, 1, 7]⟩,.terminal⟩,⟨⟨14274855095309193,[4, 11, 5, 6, 1, 9, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨18751734541831327,[4, 11, 5, 6, 12, 1, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨21014996701115376,[4, 0, 5, 6, 1, 7, 10]⟩,(.rotate 1 .terminal)⟩]
def t34281 : CornerProof.Search := .done
def c34289 : Cut := ⟨34289,[(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-7534522176590841,-6458161865649292),(-19037877553598949,-17678029156913310),(-10369275131802329,-8628645405038677),(-5439393586742557,-4079545190056918),(0,1429901528601418)]⟩
def f34289 : AnnotatedLeaf := [⟨⟨18016007699672039,[4, 11, 2, 1, 7]⟩,.terminal⟩,⟨⟨14274855095309193,[4, 11, 5, 6, 1, 9, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18751734541831327,[4, 11, 5, 6, 12, 1, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21014996701115376,[4, 0, 5, 6, 1, 7, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t34289 : CornerProof.Search := .done
def cuts : List Cut := [c34126,c34128,c34137,c34142,c34143,c34145,c34153,c34158,c34160,c34197,c34201,c34245,c34249,c34259,c34274,c34279,c34281,c34289]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34126,t34126,c34126.box),(f34128,t34128,c34128.box),(f34137,t34137,c34137.box),(f34142,t34142,c34142.box),(f34143,t34143,c34143.box),(f34145,t34145,c34145.box),(f34153,t34153,c34153.box),(f34158,t34158,c34158.box),(f34160,t34160,c34160.box),(f34197,t34197,c34197.box),(f34201,t34201,c34201.box),(f34245,t34245,c34245.box),(f34249,t34249,c34249.box),(f34259,t34259,c34259.box),(f34274,t34274,c34274.box),(f34279,t34279,c34279.box),(f34281,t34281,c34281.box),(f34289,t34289,c34289.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34126 : FifthStrict.CornerKernel.rawCheck f34126 t34126 c34126.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34126 : StrictCut c34126 := physical c34126 f34126 t34126 check34126
theorem check34128 : FifthStrict.CornerKernel.rawCheck f34128 t34128 c34128.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34128 : StrictCut c34128 := physical c34128 f34128 t34128 check34128
theorem check34137 : FifthStrict.CornerKernel.rawCheck f34137 t34137 c34137.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34137 : StrictCut c34137 := physical c34137 f34137 t34137 check34137
theorem check34142 : FifthStrict.CornerKernel.rawCheck f34142 t34142 c34142.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34142 : StrictCut c34142 := physical c34142 f34142 t34142 check34142
theorem check34143 : FifthStrict.CornerKernel.rawCheck f34143 t34143 c34143.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34143 : StrictCut c34143 := physical c34143 f34143 t34143 check34143
theorem check34145 : FifthStrict.CornerKernel.rawCheck f34145 t34145 c34145.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34145 : StrictCut c34145 := physical c34145 f34145 t34145 check34145
theorem check34153 : FifthStrict.CornerKernel.rawCheck f34153 t34153 c34153.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34153 : StrictCut c34153 := physical c34153 f34153 t34153 check34153
theorem check34158 : FifthStrict.CornerKernel.rawCheck f34158 t34158 c34158.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34158 : StrictCut c34158 := physical c34158 f34158 t34158 check34158
theorem check34160 : FifthStrict.CornerKernel.rawCheck f34160 t34160 c34160.box = true := check_of_batch batchCheckOK 8 rfl
theorem area34160 : StrictCut c34160 := physical c34160 f34160 t34160 check34160
theorem check34197 : FifthStrict.CornerKernel.rawCheck f34197 t34197 c34197.box = true := check_of_batch batchCheckOK 9 rfl
theorem area34197 : StrictCut c34197 := physical c34197 f34197 t34197 check34197
theorem check34201 : FifthStrict.CornerKernel.rawCheck f34201 t34201 c34201.box = true := check_of_batch batchCheckOK 10 rfl
theorem area34201 : StrictCut c34201 := physical c34201 f34201 t34201 check34201
theorem check34245 : FifthStrict.CornerKernel.rawCheck f34245 t34245 c34245.box = true := check_of_batch batchCheckOK 11 rfl
theorem area34245 : StrictCut c34245 := physical c34245 f34245 t34245 check34245
theorem check34249 : FifthStrict.CornerKernel.rawCheck f34249 t34249 c34249.box = true := check_of_batch batchCheckOK 12 rfl
theorem area34249 : StrictCut c34249 := physical c34249 f34249 t34249 check34249
theorem check34259 : FifthStrict.CornerKernel.rawCheck f34259 t34259 c34259.box = true := check_of_batch batchCheckOK 13 rfl
theorem area34259 : StrictCut c34259 := physical c34259 f34259 t34259 check34259
theorem check34274 : FifthStrict.CornerKernel.rawCheck f34274 t34274 c34274.box = true := check_of_batch batchCheckOK 14 rfl
theorem area34274 : StrictCut c34274 := physical c34274 f34274 t34274 check34274
theorem check34279 : FifthStrict.CornerKernel.rawCheck f34279 t34279 c34279.box = true := check_of_batch batchCheckOK 15 rfl
theorem area34279 : StrictCut c34279 := physical c34279 f34279 t34279 check34279
theorem check34281 : FifthStrict.CornerKernel.rawCheck f34281 t34281 c34281.box = true := check_of_batch batchCheckOK 16 rfl
theorem area34281 : StrictCut c34281 := physical c34281 f34281 t34281 check34281
theorem check34289 : FifthStrict.CornerKernel.rawCheck f34289 t34289 c34289.box = true := check_of_batch batchCheckOK 17 rfl
theorem area34289 : StrictCut c34289 := physical c34289 f34289 t34289 check34289
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34126
  · exact area34128
  · exact area34137
  · exact area34142
  · exact area34143
  · exact area34145
  · exact area34153
  · exact area34158
  · exact area34160
  · exact area34197
  · exact area34201
  · exact area34245
  · exact area34249
  · exact area34259
  · exact area34274
  · exact area34279
  · exact area34281
  · exact area34289
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0589
