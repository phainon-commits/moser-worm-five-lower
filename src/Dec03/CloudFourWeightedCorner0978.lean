import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0978
def c19149 : Cut := ⟨19149,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]⟩
def f19149 : AnnotatedLeaf := [⟨⟨33076056887217181,[0, 8, 1, 11, 4]⟩,.terminal⟩,⟨⟨38981537150710754,[0, 8, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t19149 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (2,0) (.branch (2,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done) .done) .done))
def c20205 : Cut := ⟨20205,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,21222713256085320),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]⟩
def f20205 : AnnotatedLeaf := [⟨⟨15027934126688755,[4, 7, 0, 8, 3, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨57029659911239180,[0, 2, 8, 5, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩]
def t20205 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done (.branch (0,1) .done (.branch (1,2) (.branch (1,0) .done .done) .done))) (.branch (1,1) .done (.branch (1,0) .done .done)))
def c20982 : Cut := ⟨20982,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f20982 : AnnotatedLeaf := [⟨⟨40163423574335432,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨31894170463592503,[0, 6, 2, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩]
def t20982 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (2,3) (.branch (1,0) .done (.branch (0,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)) .done)) .done)
def c21170 : Cut := ⟨21170,[(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12273555580961458,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f21170 : AnnotatedLeaf := [⟨⟨31909965272032834,[0, 9, 8, 5, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40147628765895101,[0, 2, 10, 11, 3, 7]⟩,(.rotate 1 .terminal)⟩]
def t21170 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,0) (.branch (1,0) .done (.branch (0,3) (.branch (0,0) (.branch (1,3) .done .done) .done) .done)) .done) .done))
def c21252 : Cut := ⟨21252,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(6458161865649291,7534522176590839),(-11558711371827934,-10878787173485114),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f21252 : AnnotatedLeaf := [⟨⟨48314848611710701,[9, 2, 5, 1, 11, 4, 7, 12]⟩,.terminal⟩,⟨⟨23742745426217234,[9, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t21252 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (0,0) (.branch (0,3) .done .done) .done)))) .done) .done)
def c26440 : Cut := ⟨26440,[(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(3229080932824645,4305441243766194)]⟩
def f26440 : AnnotatedLeaf := [⟨⟨31324659017715691,[0, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨40732935020212244,[12, 0, 8, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t26440 : CornerProof.Search := (.branch (1,0) (.branch (0,1) .done (.branch (2,1) (.branch (2,3) .done (.branch (1,1) (.branch (2,0) .done (.branch (1,3) .done .done)) .done)) .done)) .done)
def c26621 : Cut := ⟨26621,[(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-8159090380113836,-6119317785085377),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f26621 : AnnotatedLeaf := [⟨⟨46309847138469266,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25747746899458669,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26621 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) (.branch (0,1) (.branch (0,3) .done (.branch (2,1) (.branch (1,3) (.branch (0,0) .done .done) .done) .done)) .done) .done))
def c27495 : Cut := ⟨27495,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27495 : AnnotatedLeaf := [⟨⟨36587477631996126,[0, 2, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35470116405931809,[5, 6, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t27495 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (1,1) .done (.branch (0,0) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (1,0) .done .done))))) .done) .done)
def cuts : List Cut := [c19149,c20205,c20982,c21170,c21252,c26440,c26621,c27495]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19149,t19149,c19149.box),(f20205,t20205,c20205.box),(f20982,t20982,c20982.box),(f21170,t21170,c21170.box),(f21252,t21252,c21252.box),(f26440,t26440,c26440.box),(f26621,t26621,c26621.box),(f27495,t27495,c27495.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19149 : FifthStrict.CornerKernel.rawCheck f19149 t19149 c19149.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19149 : StrictCut c19149 := physical c19149 f19149 t19149 check19149
theorem check20205 : FifthStrict.CornerKernel.rawCheck f20205 t20205 c20205.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20205 : StrictCut c20205 := physical c20205 f20205 t20205 check20205
theorem check20982 : FifthStrict.CornerKernel.rawCheck f20982 t20982 c20982.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20982 : StrictCut c20982 := physical c20982 f20982 t20982 check20982
theorem check21170 : FifthStrict.CornerKernel.rawCheck f21170 t21170 c21170.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21170 : StrictCut c21170 := physical c21170 f21170 t21170 check21170
theorem check21252 : FifthStrict.CornerKernel.rawCheck f21252 t21252 c21252.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21252 : StrictCut c21252 := physical c21252 f21252 t21252 check21252
theorem check26440 : FifthStrict.CornerKernel.rawCheck f26440 t26440 c26440.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26440 : StrictCut c26440 := physical c26440 f26440 t26440 check26440
theorem check26621 : FifthStrict.CornerKernel.rawCheck f26621 t26621 c26621.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26621 : StrictCut c26621 := physical c26621 f26621 t26621 check26621
theorem check27495 : FifthStrict.CornerKernel.rawCheck f27495 t27495 c27495.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27495 : StrictCut c27495 := physical c27495 f27495 t27495 check27495
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19149
  · exact area20205
  · exact area20982
  · exact area21170
  · exact area21252
  · exact area26440
  · exact area26621
  · exact area27495
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0978
