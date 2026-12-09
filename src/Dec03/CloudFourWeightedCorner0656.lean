import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0656
def c21090 : Cut := ⟨21090,[(63668139768255964,66026219018932111),(91965090776369723,95502209652383943),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f21090 : AnnotatedLeaf := [⟨⟨48193798338910445,[0, 9, 8, 2, 5, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨23863795699017490,[0, 9, 8, 2, 5, 1, 3, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t21090 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (2,1) .done .done) .done) .done))
def c21126 : Cut := ⟨21126,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-7712103793641671,-4305441243766195),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4280845825193229)]⟩
def f21126 : AnnotatedLeaf := [⟨⟨53344452102311442,[0, 9, 2, 5, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18713141935616493,[0, 2, 1, 11, 12]⟩,.terminal⟩]
def t21126 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) (.branch (1,0) (.branch (2,0) .done .done) .done) .done))
def c21235 : Cut := ⟨21235,[(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-2719696793371279,0),(9687242798473936,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f21235 : AnnotatedLeaf := [⟨⟨41414447818287622,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30643146219640313,[0, 9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t21235 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done .done) .done)))
def c21559 : Cut := ⟨21559,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-8159090380113836,-5439393586742557),(-2906185089333168,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f21559 : AnnotatedLeaf := [⟨⟨23807801832360843,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨48249792205567092,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t21559 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) (.branch (1,3) .done (.branch (0,1) .done .done)) .done))
def c21589 : Cut := ⟨21589,[(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]⟩
def f21589 : AnnotatedLeaf := [⟨⟨35480363428149566,[4, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36577230609778369,[4, 2, 7, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t21589 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) (.branch (0,0) .done .done) .done)) .done)
def c21697 : Cut := ⟨21697,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(0,10611356628042660),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-2152720621883098,0)]⟩
def f21697 : AnnotatedLeaf := [⟨⟨23013276714042546,[0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨49044317323885389,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t21697 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done) .done)
def c25891 : Cut := ⟨25891,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f25891 : AnnotatedLeaf := [⟨⟨37795310482024388,[0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34262283555903547,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25891 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def c25914 : Cut := ⟨25914,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f25914 : AnnotatedLeaf := [⟨⟨29693476345557150,[4, 0, 6, 7, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨42364117692370785,[4, 0, 6, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t25914 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done))
def cuts : List Cut := [c21090,c21126,c21235,c21559,c21589,c21697,c25891,c25914]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21090,t21090,c21090.box),(f21126,t21126,c21126.box),(f21235,t21235,c21235.box),(f21559,t21559,c21559.box),(f21589,t21589,c21589.box),(f21697,t21697,c21697.box),(f25891,t25891,c25891.box),(f25914,t25914,c25914.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21090 : FifthStrict.CornerKernel.rawCheck f21090 t21090 c21090.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21090 : StrictCut c21090 := physical c21090 f21090 t21090 check21090
theorem check21126 : FifthStrict.CornerKernel.rawCheck f21126 t21126 c21126.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21126 : StrictCut c21126 := physical c21126 f21126 t21126 check21126
theorem check21235 : FifthStrict.CornerKernel.rawCheck f21235 t21235 c21235.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21235 : StrictCut c21235 := physical c21235 f21235 t21235 check21235
theorem check21559 : FifthStrict.CornerKernel.rawCheck f21559 t21559 c21559.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21559 : StrictCut c21559 := physical c21559 f21559 t21559 check21559
theorem check21589 : FifthStrict.CornerKernel.rawCheck f21589 t21589 c21589.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21589 : StrictCut c21589 := physical c21589 f21589 t21589 check21589
theorem check21697 : FifthStrict.CornerKernel.rawCheck f21697 t21697 c21697.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21697 : StrictCut c21697 := physical c21697 f21697 t21697 check21697
theorem check25891 : FifthStrict.CornerKernel.rawCheck f25891 t25891 c25891.box = true := check_of_batch batchCheckOK 6 rfl
theorem area25891 : StrictCut c25891 := physical c25891 f25891 t25891 check25891
theorem check25914 : FifthStrict.CornerKernel.rawCheck f25914 t25914 c25914.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25914 : StrictCut c25914 := physical c25914 f25914 t25914 check25914
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21090
  · exact area21126
  · exact area21235
  · exact area21559
  · exact area21589
  · exact area21697
  · exact area25891
  · exact area25914
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0656
