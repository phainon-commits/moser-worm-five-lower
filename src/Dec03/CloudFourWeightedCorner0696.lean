import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0696
def c4893 : Cut := ⟨4893,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f4893 : AnnotatedLeaf := [⟨⟨29708635317787691,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2107927315586111,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨12296173162693270,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27944858241860861,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t4893 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,1) (.branch (1,0) .done .done) .done) .done))
def c5177 : Cut := ⟨5177,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f5177 : AnnotatedLeaf := [⟨⟨34131526764898412,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3164225207080432,[0, 2, 8, 11, 5, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12518005852645951,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22243836213303139,[0, 9, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t5177 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done)) .done)
def c5429 : Cut := ⟨5429,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f5429 : AnnotatedLeaf := [⟨⟨5240056057909474,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨120938367477652,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨31606870742874661,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨35089728869666146,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t5429 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done) .done)
def c5599 : Cut := ⟨5599,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8620268709731768),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5599 : AnnotatedLeaf := [⟨⟨6824756958162719,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9495557555219286,[2, 10, 1, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨4862077866223795,[0, 9, 6, 2, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨50875201658322134,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5599 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) .done .done))))
def c5995 : Cut := ⟨5995,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f5995 : AnnotatedLeaf := [⟨⟨1547933380845017,[0, 9, 7, 1, 11, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨2438695667399015,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4507456726264158,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨63563508263419744,[0, 9, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t5995 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))
def c6218 : Cut := ⟨6218,[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(44659855632826,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6218 : AnnotatedLeaf := [⟨⟨10149529085657797,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨574332243033137,[4, 0, 2, 7, 1]⟩,.terminal⟩,⟨⟨33195280788238952,[4, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28138451920998048,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t6218 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (1,1) .done .done))) .done)
def c6427 : Cut := ⟨6427,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6427 : AnnotatedLeaf := [⟨⟨1761925846040327,[2, 1, 11, 8, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8312822887405973,[4, 9, 6, 1, 11]⟩,.terminal⟩,⟨⟨16401200708620570,[2, 6, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨45581644595861063,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t6427 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done (.branch (2,1) (.branch (2,0) .done .done) .done)) .done)
def c6473 : Cut := ⟨6473,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f6473 : AnnotatedLeaf := [⟨⟨8117227944396748,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11053610858181736,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨30109502377944602,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22777252857404848,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6473 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done .done)) .done) .done)
def cuts : List Cut := [c4893,c5177,c5429,c5599,c5995,c6218,c6427,c6473]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4893,t4893,c4893.box),(f5177,t5177,c5177.box),(f5429,t5429,c5429.box),(f5599,t5599,c5599.box),(f5995,t5995,c5995.box),(f6218,t6218,c6218.box),(f6427,t6427,c6427.box),(f6473,t6473,c6473.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4893 : FifthStrict.CornerKernel.rawCheck f4893 t4893 c4893.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4893 : StrictCut c4893 := physical c4893 f4893 t4893 check4893
theorem check5177 : FifthStrict.CornerKernel.rawCheck f5177 t5177 c5177.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5177 : StrictCut c5177 := physical c5177 f5177 t5177 check5177
theorem check5429 : FifthStrict.CornerKernel.rawCheck f5429 t5429 c5429.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5429 : StrictCut c5429 := physical c5429 f5429 t5429 check5429
theorem check5599 : FifthStrict.CornerKernel.rawCheck f5599 t5599 c5599.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5599 : StrictCut c5599 := physical c5599 f5599 t5599 check5599
theorem check5995 : FifthStrict.CornerKernel.rawCheck f5995 t5995 c5995.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5995 : StrictCut c5995 := physical c5995 f5995 t5995 check5995
theorem check6218 : FifthStrict.CornerKernel.rawCheck f6218 t6218 c6218.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6218 : StrictCut c6218 := physical c6218 f6218 t6218 check6218
theorem check6427 : FifthStrict.CornerKernel.rawCheck f6427 t6427 c6427.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6427 : StrictCut c6427 := physical c6427 f6427 t6427 check6427
theorem check6473 : FifthStrict.CornerKernel.rawCheck f6473 t6473 c6473.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6473 : StrictCut c6473 := physical c6473 f6473 t6473 check6473
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4893
  · exact area5177
  · exact area5429
  · exact area5599
  · exact area5995
  · exact area6218
  · exact area6427
  · exact area6473
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0696
