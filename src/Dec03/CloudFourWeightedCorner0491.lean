import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0491
def c20525 : Cut := ⟨20525,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f20525 : AnnotatedLeaf := [⟨⟨14572710204296551,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14598635373709893,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42886248459921491,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20525 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c20571 : Cut := ⟨20571,[(63668139768255964,66026219018932111),(311266461089251372,328952055469322472),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-11991682846331713,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f20571 : AnnotatedLeaf := [⟨⟨15336703526551365,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36408463402269097,[0, 2, 10, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20312427109107473,[0, 9, 2, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t20571 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,0) .done .done)) .done)
def c20694 : Cut := ⟨20694,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-8610882487532389,-4305441243766195)]⟩
def f20694 : AnnotatedLeaf := [⟨⟨4339681643358730,[4, 6, 2, 10, 1, 3]⟩,(.rotate 5 .terminal)⟩,⟨⟨41499609806377288,[4, 0, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26218302588191916,[4, 0, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t20694 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) (.branch (2,0) .done .done) .done))
def c21030 : Cut := ⟨21030,[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f21030 : AnnotatedLeaf := [⟨⟨1458988008780390,[0, 9, 2, 10, 1, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32675446640325422,[0, 9, 5, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37923159388822122,[0, 9, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21030 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c21034 : Cut := ⟨21034,[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f21034 : AnnotatedLeaf := [⟨⟨1458988008780390,[0, 9, 2, 10, 1, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32675446640325422,[0, 9, 5, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37923159388822122,[0, 9, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21034 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c21048 : Cut := ⟨21048,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f21048 : AnnotatedLeaf := [⟨⟨40175586175633094,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6523415781658158,[0, 8, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨25358592080636683,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩]
def t21048 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (2,3) .done .done) .done) .done)
def c21138 : Cut := ⟨21138,[(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]⟩
def f21138 : AnnotatedLeaf := [⟨⟨19827426014185015,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22318714357744493,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29911453665998426,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21138 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (0,1) .done .done) .done))
def c21455 : Cut := ⟨21455,[(0,9432317002704587),(113187804032455044,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f21455 : AnnotatedLeaf := [⟨⟨24578239177856171,[0, 2, 3, 12, 1, 6, 4, 7, 10]⟩,(.cut 4 8 true (.side 6 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23382009762195837,[0, 8, 12, 1, 9, 4, 7, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24097345097875926,[10, 0, 2, 5, 12, 1, 9, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21455 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c20525,c20571,c20694,c21030,c21034,c21048,c21138,c21455]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20525,t20525,c20525.box),(f20571,t20571,c20571.box),(f20694,t20694,c20694.box),(f21030,t21030,c21030.box),(f21034,t21034,c21034.box),(f21048,t21048,c21048.box),(f21138,t21138,c21138.box),(f21455,t21455,c21455.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20525 : FifthStrict.CornerKernel.rawCheck f20525 t20525 c20525.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20525 : StrictCut c20525 := physical c20525 f20525 t20525 check20525
theorem check20571 : FifthStrict.CornerKernel.rawCheck f20571 t20571 c20571.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20571 : StrictCut c20571 := physical c20571 f20571 t20571 check20571
theorem check20694 : FifthStrict.CornerKernel.rawCheck f20694 t20694 c20694.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20694 : StrictCut c20694 := physical c20694 f20694 t20694 check20694
theorem check21030 : FifthStrict.CornerKernel.rawCheck f21030 t21030 c21030.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21030 : StrictCut c21030 := physical c21030 f21030 t21030 check21030
theorem check21034 : FifthStrict.CornerKernel.rawCheck f21034 t21034 c21034.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21034 : StrictCut c21034 := physical c21034 f21034 t21034 check21034
theorem check21048 : FifthStrict.CornerKernel.rawCheck f21048 t21048 c21048.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21048 : StrictCut c21048 := physical c21048 f21048 t21048 check21048
theorem check21138 : FifthStrict.CornerKernel.rawCheck f21138 t21138 c21138.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21138 : StrictCut c21138 := physical c21138 f21138 t21138 check21138
theorem check21455 : FifthStrict.CornerKernel.rawCheck f21455 t21455 c21455.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21455 : StrictCut c21455 := physical c21455 f21455 t21455 check21455
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20525
  · exact area20571
  · exact area20694
  · exact area21030
  · exact area21034
  · exact area21048
  · exact area21138
  · exact area21455
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0491
