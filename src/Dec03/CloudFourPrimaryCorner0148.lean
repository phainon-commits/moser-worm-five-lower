import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0148
def c31601 : Cut := ⟨31601,[(70742377520284405,71921417145622478),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-13352721814614844,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f31601 : AnnotatedLeaf := [⟨⟨67587602371792384,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨4469991666135552,[0, 6, 2, 1, 4]⟩,.terminal⟩]
def t31601 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) (.branch (1,3) (.branch (1,1) .done .done) .done) .done))
def c31678 : Cut := ⟨31678,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(1768559438007110,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31678 : AnnotatedLeaf := [⟨⟨62820135111489792,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨9237458926438144,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩]
def t31678 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,0) .done (.branch (0,3) .done .done))))
def c281 : Cut := ⟨281,[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-8610882487532389,-8341792409797002),(-16998104958570491,-16318180760227671),(-14459112848447639,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-568812559272237)]⟩
def f281 : AnnotatedLeaf := [⟨⟨28823968652797184,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨25445199409464832,[5, 1, 3, 7, 4, 0]⟩,.terminal⟩,⟨⟨17788425975665920,[0, 5, 2, 1, 7, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t281 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done) .done)
def c525 : Cut := ⟨525,[(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,3229080932824645),(-16318180760227671,-13598483966856393),(1282372972295984,4305441243766194),(-5439393586742557,-2719696793371279),(-4023660742856818,0)]⟩
def f525 : AnnotatedLeaf := [⟨⟨24584528579392768,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨35363991637209344,[1, 4, 7, 0, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12109073821325824,[0, 2, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t525 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done)
def c548 : Cut := ⟨548,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8476337448664694,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f548 : AnnotatedLeaf := [⟨⟨42742378732667648,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11411456821417984,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17903758483842304,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t548 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done)
def c646 : Cut := ⟨646,[(9432317002704587,18864634005409174),(123799160660497704,125567720098504814),(0,7074237752028440),(0,3582904616253143),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f646 : AnnotatedLeaf := [⟨⟨50631703441105920,[8, 5, 1, 4, 0]⟩,.terminal⟩,⟨⟨2135315796204032,[8, 5, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨19290574800617984,[0, 2, 1, 4]⟩,.terminal⟩]
def t646 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,2) (.branch (1,3) .done .done) .done) .done))
def c647 : Cut := ⟨647,[(9432317002704587,18864634005409174),(123799160660497704,125567720098504814),(0,7074237752028440),(0,3582933439290758),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f647 : AnnotatedLeaf := [⟨⟨50631703441105920,[8, 5, 1, 4, 0]⟩,.terminal⟩,⟨⟨2135315796204032,[8, 5, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨19290574800617984,[0, 2, 1, 4]⟩,.terminal⟩]
def t647 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,2) (.branch (1,3) .done .done) .done) .done))
def c861 : Cut := ⟨861,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4759469388399738,-4079545190056918),(-538180155470775,0)]⟩
def f861 : AnnotatedLeaf := [⟨⟨30276506787798272,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨3864200221970688,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨37916887028158976,[2, 1, 3, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t861 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done)))
def cuts : List Cut := [c31601,c31678,c281,c525,c548,c646,c647,c861]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31601,t31601,c31601.box),(f31678,t31678,c31678.box),(f281,t281,c281.box),(f525,t525,c525.box),(f548,t548,c548.box),(f646,t646,c646.box),(f647,t647,c647.box),(f861,t861,c861.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31601 : FifthStrict.CornerKernel.rawCheck f31601 t31601 c31601.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31601 : StrictCut c31601 := physical c31601 f31601 t31601 check31601
theorem check31678 : FifthStrict.CornerKernel.rawCheck f31678 t31678 c31678.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31678 : StrictCut c31678 := physical c31678 f31678 t31678 check31678
theorem check281 : FifthStrict.CornerKernel.rawCheck f281 t281 c281.box = true := check_of_batch batchCheckOK 2 rfl
theorem area281 : StrictCut c281 := physical c281 f281 t281 check281
theorem check525 : FifthStrict.CornerKernel.rawCheck f525 t525 c525.box = true := check_of_batch batchCheckOK 3 rfl
theorem area525 : StrictCut c525 := physical c525 f525 t525 check525
theorem check548 : FifthStrict.CornerKernel.rawCheck f548 t548 c548.box = true := check_of_batch batchCheckOK 4 rfl
theorem area548 : StrictCut c548 := physical c548 f548 t548 check548
theorem check646 : FifthStrict.CornerKernel.rawCheck f646 t646 c646.box = true := check_of_batch batchCheckOK 5 rfl
theorem area646 : StrictCut c646 := physical c646 f646 t646 check646
theorem check647 : FifthStrict.CornerKernel.rawCheck f647 t647 c647.box = true := check_of_batch batchCheckOK 6 rfl
theorem area647 : StrictCut c647 := physical c647 f647 t647 check647
theorem check861 : FifthStrict.CornerKernel.rawCheck f861 t861 c861.box = true := check_of_batch batchCheckOK 7 rfl
theorem area861 : StrictCut c861 := physical c861 f861 t861 check861
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31601
  · exact area31678
  · exact area281
  · exact area525
  · exact area548
  · exact area646
  · exact area647
  · exact area861
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0148
