import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0247
def c28039 : Cut := ⟨28039,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f28039 : AnnotatedLeaf := [⟨⟨46835403956386100,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨25222190081541835,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28039 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c28105 : Cut := ⟨28105,[(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f28105 : AnnotatedLeaf := [⟨⟨23596686412484611,[0, 9, 2, 1, 11, 5, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨48460907625443324,[0, 9, 7, 3, 1, 11, 4, 6]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t28105 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def c28224 : Cut := ⟨28224,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f28224 : AnnotatedLeaf := [⟨⟨34746946896570322,[0, 6, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37310647141357613,[0, 2, 1, 3, 5]⟩,.terminal⟩]
def t28224 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def c28651 : Cut := ⟨28651,[(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]⟩
def f28651 : AnnotatedLeaf := [⟨⟨42176312760050634,[8, 0, 2, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29881281277877301,[8, 0, 2, 6, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t28651 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done .done) .done)
def c28679 : Cut := ⟨28679,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-4403133326883114),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]⟩
def f28679 : AnnotatedLeaf := [⟨⟨42011919412091001,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30045674625836934,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28679 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c28681 : Cut := ⟨28681,[(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f28681 : AnnotatedLeaf := [⟨⟨42011919412091001,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30045674625836934,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28681 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def c28684 : Cut := ⟨28684,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f28684 : AnnotatedLeaf := [⟨⟨11794250875332906,[4, 0, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨60263343162595029,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t28684 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done .done) .done)
def c28875 : Cut := ⟨28875,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]⟩
def f28875 : AnnotatedLeaf := [⟨⟨33182568963959533,[6, 7, 12, 1, 8, 10, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38875025073968402,[6, 7, 1, 8, 10, 0]⟩,(.rotate 1 .terminal)⟩]
def t28875 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done .done) .done)
def cuts : List Cut := [c28039,c28105,c28224,c28651,c28679,c28681,c28684,c28875]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28039,t28039,c28039.box),(f28105,t28105,c28105.box),(f28224,t28224,c28224.box),(f28651,t28651,c28651.box),(f28679,t28679,c28679.box),(f28681,t28681,c28681.box),(f28684,t28684,c28684.box),(f28875,t28875,c28875.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28039 : FifthStrict.CornerKernel.rawCheck f28039 t28039 c28039.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28039 : StrictCut c28039 := physical c28039 f28039 t28039 check28039
theorem check28105 : FifthStrict.CornerKernel.rawCheck f28105 t28105 c28105.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28105 : StrictCut c28105 := physical c28105 f28105 t28105 check28105
theorem check28224 : FifthStrict.CornerKernel.rawCheck f28224 t28224 c28224.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28224 : StrictCut c28224 := physical c28224 f28224 t28224 check28224
theorem check28651 : FifthStrict.CornerKernel.rawCheck f28651 t28651 c28651.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28651 : StrictCut c28651 := physical c28651 f28651 t28651 check28651
theorem check28679 : FifthStrict.CornerKernel.rawCheck f28679 t28679 c28679.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28679 : StrictCut c28679 := physical c28679 f28679 t28679 check28679
theorem check28681 : FifthStrict.CornerKernel.rawCheck f28681 t28681 c28681.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28681 : StrictCut c28681 := physical c28681 f28681 t28681 check28681
theorem check28684 : FifthStrict.CornerKernel.rawCheck f28684 t28684 c28684.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28684 : StrictCut c28684 := physical c28684 f28684 t28684 check28684
theorem check28875 : FifthStrict.CornerKernel.rawCheck f28875 t28875 c28875.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28875 : StrictCut c28875 := physical c28875 f28875 t28875 check28875
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28039
  · exact area28105
  · exact area28224
  · exact area28651
  · exact area28679
  · exact area28681
  · exact area28684
  · exact area28875
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0247
