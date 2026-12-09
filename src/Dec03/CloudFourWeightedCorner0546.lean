import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0546
def c26933 : Cut := ⟨26933,[(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f26933 : AnnotatedLeaf := [⟨⟨38328874161946809,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20051518306223056,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7933544137928359,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5743657431829711,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26933 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)
def c27006 : Cut := ⟨27006,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f27006 : AnnotatedLeaf := [⟨⟨7156348135310351,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18213264408388879,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20154629152263075,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26533352341965628,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27006 : CornerProof.Search := (.branch (1,3) (.branch (2,3) (.branch (1,0) .done .done) .done) .done)
def c27080 : Cut := ⟨27080,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f27080 : AnnotatedLeaf := [⟨⟨53659916213784224,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1710660252827336,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9518220182442930,[0, 9, 6, 2, 7, 1, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7168797388873444,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t27080 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c27120 : Cut := ⟨27120,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f27120 : AnnotatedLeaf := [⟨⟨9224418313120206,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨42813883684360180,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9717606571564827,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10301685468882722,[0, 9, 6, 2, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t27120 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c27319 : Cut := ⟨27319,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4168779693217622,0)]⟩
def f27319 : AnnotatedLeaf := [⟨⟨14640212389296995,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13523867823826958,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨25026912056144011,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18866601768659970,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27319 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (0,0) .done .done)) .done)
def c27426 : Cut := ⟨27426,[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27426 : AnnotatedLeaf := [⟨⟨7897520088777057,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨39187430052343898,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7302256916115753,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17670386980691225,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27426 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)
def c27474 : Cut := ⟨27474,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,10611356628042660),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27474 : AnnotatedLeaf := [⟨⟨17965394950022956,[0, 9, 2, 7, 1, 3, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15105258482332509,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1424649971147932,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨37562290634424537,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t27474 : CornerProof.Search := (.branch (0,0) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def c27517 : Cut := ⟨27517,[(58951981266903670,61310060517579817),(17685594380071100,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-21757574346970227,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f27517 : AnnotatedLeaf := [⟨⟨17338379725325647,[4, 0, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5334542720438613,[4, 5, 6, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17050406739187812,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨32334264852975862,[4, 0, 5, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t27517 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)
def cuts : List Cut := [c26933,c27006,c27080,c27120,c27319,c27426,c27474,c27517]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26933,t26933,c26933.box),(f27006,t27006,c27006.box),(f27080,t27080,c27080.box),(f27120,t27120,c27120.box),(f27319,t27319,c27319.box),(f27426,t27426,c27426.box),(f27474,t27474,c27474.box),(f27517,t27517,c27517.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26933 : FifthStrict.CornerKernel.rawCheck f26933 t26933 c26933.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26933 : StrictCut c26933 := physical c26933 f26933 t26933 check26933
theorem check27006 : FifthStrict.CornerKernel.rawCheck f27006 t27006 c27006.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27006 : StrictCut c27006 := physical c27006 f27006 t27006 check27006
theorem check27080 : FifthStrict.CornerKernel.rawCheck f27080 t27080 c27080.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27080 : StrictCut c27080 := physical c27080 f27080 t27080 check27080
theorem check27120 : FifthStrict.CornerKernel.rawCheck f27120 t27120 c27120.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27120 : StrictCut c27120 := physical c27120 f27120 t27120 check27120
theorem check27319 : FifthStrict.CornerKernel.rawCheck f27319 t27319 c27319.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27319 : StrictCut c27319 := physical c27319 f27319 t27319 check27319
theorem check27426 : FifthStrict.CornerKernel.rawCheck f27426 t27426 c27426.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27426 : StrictCut c27426 := physical c27426 f27426 t27426 check27426
theorem check27474 : FifthStrict.CornerKernel.rawCheck f27474 t27474 c27474.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27474 : StrictCut c27474 := physical c27474 f27474 t27474 check27474
theorem check27517 : FifthStrict.CornerKernel.rawCheck f27517 t27517 c27517.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27517 : StrictCut c27517 := physical c27517 f27517 t27517 check27517
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26933
  · exact area27006
  · exact area27080
  · exact area27120
  · exact area27319
  · exact area27426
  · exact area27474
  · exact area27517
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0546
