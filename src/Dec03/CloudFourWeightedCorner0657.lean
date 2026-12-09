import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0657
def c25929 : Cut := ⟨25929,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f25929 : AnnotatedLeaf := [⟨⟨11658630989363746,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨60398963048564189,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩]
def t25929 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (2,1) .done .done))))
def c26124 : Cut := ⟨26124,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f26124 : AnnotatedLeaf := [⟨⟨16323994438972243,[6, 7, 12, 1, 10, 11, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨55733599598955692,[4, 0, 6, 7, 12, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t26124 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done)))
def c26176 : Cut := ⟨26176,[(56593902016227524,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-12916323731298583,-8912539355181187),(-8159090380113836,-5439393586742557),(-16733615848286417,-12916323731298583),(0,1359848396685639),(-4305441243766195,0)]⟩
def f26176 : AnnotatedLeaf := [⟨⟨33105480741051441,[0, 5, 6, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨38952113296876494,[0, 9, 2, 10, 1, 7, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t26176 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (2,3) (.branch (1,1) .done .done) .done)) .done)
def c26429 : Cut := ⟨26429,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,12835128513760705),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f26429 : AnnotatedLeaf := [⟨⟨33373088666135062,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38684505371792873,[0, 9, 8, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t26429 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (2,0) .done (.branch (0,3) .done .done))) .done)
def c26433 : Cut := ⟨26433,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f26433 : AnnotatedLeaf := [⟨⟨47584574223577074,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨24473019814350861,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩]
def t26433 : CornerProof.Search := (.branch (1,0) (.branch (0,1) .done (.branch (1,3) (.branch (1,1) .done .done) .done)) .done)
def c26697 : Cut := ⟨26697,[(0,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f26697 : AnnotatedLeaf := [⟨⟨28734468167574643,[5, 0, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨43323125870353292,[5, 0, 2, 7, 10, 1, 11]⟩,(.rotate 6 .terminal)⟩]
def t26697 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (0,1) .done (.branch (2,1) .done .done)) .done) .done)
def c26738 : Cut := ⟨26738,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(0,14148475504056880),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f26738 : AnnotatedLeaf := [⟨⟨50131284440611726,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21926309597316209,[0, 2, 1, 4, 5]⟩,.terminal⟩]
def t26738 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))
def c26950 : Cut := ⟨26950,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-12773182761894120,-4305441243766195),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f26950 : AnnotatedLeaf := [⟨⟨20430015282432156,[9, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨51627578755495779,[2, 1, 4, 0, 9]⟩,.terminal⟩]
def t26950 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))
def cuts : List Cut := [c25929,c26124,c26176,c26429,c26433,c26697,c26738,c26950]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25929,t25929,c25929.box),(f26124,t26124,c26124.box),(f26176,t26176,c26176.box),(f26429,t26429,c26429.box),(f26433,t26433,c26433.box),(f26697,t26697,c26697.box),(f26738,t26738,c26738.box),(f26950,t26950,c26950.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25929 : FifthStrict.CornerKernel.rawCheck f25929 t25929 c25929.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25929 : StrictCut c25929 := physical c25929 f25929 t25929 check25929
theorem check26124 : FifthStrict.CornerKernel.rawCheck f26124 t26124 c26124.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26124 : StrictCut c26124 := physical c26124 f26124 t26124 check26124
theorem check26176 : FifthStrict.CornerKernel.rawCheck f26176 t26176 c26176.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26176 : StrictCut c26176 := physical c26176 f26176 t26176 check26176
theorem check26429 : FifthStrict.CornerKernel.rawCheck f26429 t26429 c26429.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26429 : StrictCut c26429 := physical c26429 f26429 t26429 check26429
theorem check26433 : FifthStrict.CornerKernel.rawCheck f26433 t26433 c26433.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26433 : StrictCut c26433 := physical c26433 f26433 t26433 check26433
theorem check26697 : FifthStrict.CornerKernel.rawCheck f26697 t26697 c26697.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26697 : StrictCut c26697 := physical c26697 f26697 t26697 check26697
theorem check26738 : FifthStrict.CornerKernel.rawCheck f26738 t26738 c26738.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26738 : StrictCut c26738 := physical c26738 f26738 t26738 check26738
theorem check26950 : FifthStrict.CornerKernel.rawCheck f26950 t26950 c26950.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26950 : StrictCut c26950 := physical c26950 f26950 t26950 check26950
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25929
  · exact area26124
  · exact area26176
  · exact area26429
  · exact area26433
  · exact area26697
  · exact area26738
  · exact area26950
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0657
