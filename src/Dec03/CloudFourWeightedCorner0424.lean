import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0424
def c27466 : Cut := ⟨27466,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27466 : AnnotatedLeaf := [⟨⟨25674726183618830,[0, 9, 6, 2, 7, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3797973836314235,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8056674345246975,[0, 9, 2, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨24356774558093836,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10093381880441038,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨78063234213019,[0, 9, 2, 7, 3, 8, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def t27466 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done .done))
def c27476 : Cut := ⟨27476,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,0)]⟩
def f27476 : AnnotatedLeaf := [⟨⟨1546611843023750,[0, 9, 6, 2, 7, 10, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20087038192374367,[0, 9, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1796087122836597,[0, 9, 2, 7, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6100741637486431,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22217385865927063,[0, 6, 2, 7, 10, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨20309729376279725,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t27476 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c27863 : Cut := ⟨27863,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f27863 : AnnotatedLeaf := [⟨⟨3258929350002976,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25159602440627559,[0, 9, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3746808044630912,[0, 2, 10, 3, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13350316892413827,[0, 9, 7, 8, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨3487215373962506,[0, 9, 7, 8, 10, 1, 3, 11, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23054721936290153,[0, 9, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t27863 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def c27884 : Cut := ⟨27884,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]⟩
def f27884 : AnnotatedLeaf := [⟨⟨4745988110370794,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11495213650020143,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7071210358657420,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1446418712975560,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45384077281792527,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1914685924111490,[0, 9, 7, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27884 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c27981 : Cut := ⟨27981,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f27981 : AnnotatedLeaf := [⟨⟨18718173861523350,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨349575816202367,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9494861272183655,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13749725146579440,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16336934253479198,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13408323687959923,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t27981 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done .done))
def c27986 : Cut := ⟨27986,[(58951981266903670,60131020892241743),(328952055469322472,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2152720621883098,-1614540466412324),(-9518938776799475,-5439393586742557),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f27986 : AnnotatedLeaf := [⟨⟨15810654697894164,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6673468083137174,[4, 12, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2221683558429878,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18068751480607199,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3497397328172847,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25785638889686671,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t27986 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c28118 : Cut := ⟨28118,[(60131020892241743,61310060517579817),(334257733783343802,339563412097365133),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f28118 : AnnotatedLeaf := [⟨⟨16034508459244421,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨8237090203644100,[0, 2, 7, 1, 11, 8, 4, 12]⟩,.terminal⟩,⟨⟨4011723249482929,[0, 2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨3415869276608108,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19721026995807709,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨20637375853140665,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28118 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c28682 : Cut := ⟨28682,[(66026219018932111,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f28682 : AnnotatedLeaf := [⟨⟨6933069119419558,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8265538910323783,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29852789086529147,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8851581377665254,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8636612317444905,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9518003226545285,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t28682 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def cuts : List Cut := [c27466,c27476,c27863,c27884,c27981,c27986,c28118,c28682]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27466,t27466,c27466.box),(f27476,t27476,c27476.box),(f27863,t27863,c27863.box),(f27884,t27884,c27884.box),(f27981,t27981,c27981.box),(f27986,t27986,c27986.box),(f28118,t28118,c28118.box),(f28682,t28682,c28682.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27466 : FifthStrict.CornerKernel.rawCheck f27466 t27466 c27466.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27466 : StrictCut c27466 := physical c27466 f27466 t27466 check27466
theorem check27476 : FifthStrict.CornerKernel.rawCheck f27476 t27476 c27476.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27476 : StrictCut c27476 := physical c27476 f27476 t27476 check27476
theorem check27863 : FifthStrict.CornerKernel.rawCheck f27863 t27863 c27863.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27863 : StrictCut c27863 := physical c27863 f27863 t27863 check27863
theorem check27884 : FifthStrict.CornerKernel.rawCheck f27884 t27884 c27884.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27884 : StrictCut c27884 := physical c27884 f27884 t27884 check27884
theorem check27981 : FifthStrict.CornerKernel.rawCheck f27981 t27981 c27981.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27981 : StrictCut c27981 := physical c27981 f27981 t27981 check27981
theorem check27986 : FifthStrict.CornerKernel.rawCheck f27986 t27986 c27986.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27986 : StrictCut c27986 := physical c27986 f27986 t27986 check27986
theorem check28118 : FifthStrict.CornerKernel.rawCheck f28118 t28118 c28118.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28118 : StrictCut c28118 := physical c28118 f28118 t28118 check28118
theorem check28682 : FifthStrict.CornerKernel.rawCheck f28682 t28682 c28682.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28682 : StrictCut c28682 := physical c28682 f28682 t28682 check28682
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27466
  · exact area27476
  · exact area27863
  · exact area27884
  · exact area27981
  · exact area27986
  · exact area28118
  · exact area28682
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0424
