import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0459
def c21680 : Cut := ⟨21680,[(62489100142917890,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
def f21680 : AnnotatedLeaf := [⟨⟨56347688970980909,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨15709905066947026,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t21680 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) .done .done)))
def c21786 : Cut := ⟨21786,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8478012607582092)]⟩
def f21786 : AnnotatedLeaf := [⟨⟨35879154364907056,[10, 0, 6, 2, 1, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨36178439673020879,[6, 2, 1, 3, 4, 11, 0]⟩,(.rotate 1 .terminal)⟩]
def t21786 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)
def c25812 : Cut := ⟨25812,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f25812 : AnnotatedLeaf := [⟨⟨4135937715352579,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨67921656322575356,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩]
def t25812 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done .done) .done))
def c25913 : Cut := ⟨25913,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f25913 : AnnotatedLeaf := [⟨⟨26241598087768438,[4, 5, 6, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨45815995950159497,[4, 9, 6, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t25913 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done))
def c25932 : Cut := ⟨25932,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f25932 : AnnotatedLeaf := [⟨⟨64103011828662619,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7954582209265316,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t25932 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c25986 : Cut := ⟨25986,[(69563337894946331,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,0)]⟩
def f25986 : AnnotatedLeaf := [⟨⟨27144393632238800,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨44913200405689135,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t25986 : CornerProof.Search := (.branch (1,0) (.branch (0,1) (.branch (1,3) .done .done) .done) .done)
def c26237 : Cut := ⟨26237,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f26237 : AnnotatedLeaf := [⟨⟨52826813261057872,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨19230780776870063,[0, 2, 1, 7]⟩,.terminal⟩]
def t26237 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) .done (.branch (1,3) .done .done)))
def c26320 : Cut := ⟨26320,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f26320 : AnnotatedLeaf := [⟨⟨814622845986603,[7, 9, 8, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨71242971191941332,[4, 7, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t26320 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (0,1) .done .done)) .done)
def cuts : List Cut := [c21680,c21786,c25812,c25913,c25932,c25986,c26237,c26320]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21680,t21680,c21680.box),(f21786,t21786,c21786.box),(f25812,t25812,c25812.box),(f25913,t25913,c25913.box),(f25932,t25932,c25932.box),(f25986,t25986,c25986.box),(f26237,t26237,c26237.box),(f26320,t26320,c26320.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21680 : FifthStrict.CornerKernel.rawCheck f21680 t21680 c21680.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21680 : StrictCut c21680 := physical c21680 f21680 t21680 check21680
theorem check21786 : FifthStrict.CornerKernel.rawCheck f21786 t21786 c21786.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21786 : StrictCut c21786 := physical c21786 f21786 t21786 check21786
theorem check25812 : FifthStrict.CornerKernel.rawCheck f25812 t25812 c25812.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25812 : StrictCut c25812 := physical c25812 f25812 t25812 check25812
theorem check25913 : FifthStrict.CornerKernel.rawCheck f25913 t25913 c25913.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25913 : StrictCut c25913 := physical c25913 f25913 t25913 check25913
theorem check25932 : FifthStrict.CornerKernel.rawCheck f25932 t25932 c25932.box = true := check_of_batch batchCheckOK 4 rfl
theorem area25932 : StrictCut c25932 := physical c25932 f25932 t25932 check25932
theorem check25986 : FifthStrict.CornerKernel.rawCheck f25986 t25986 c25986.box = true := check_of_batch batchCheckOK 5 rfl
theorem area25986 : StrictCut c25986 := physical c25986 f25986 t25986 check25986
theorem check26237 : FifthStrict.CornerKernel.rawCheck f26237 t26237 c26237.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26237 : StrictCut c26237 := physical c26237 f26237 t26237 check26237
theorem check26320 : FifthStrict.CornerKernel.rawCheck f26320 t26320 c26320.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26320 : StrictCut c26320 := physical c26320 f26320 t26320 check26320
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21680
  · exact area21786
  · exact area25812
  · exact area25913
  · exact area25932
  · exact area25986
  · exact area26237
  · exact area26320
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0459
