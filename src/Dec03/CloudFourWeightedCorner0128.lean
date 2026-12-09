import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0128
def c29641 : Cut := ⟨29641,[(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-2719696793371279),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-2152720621883098,0)]⟩
def f29641 : AnnotatedLeaf := [⟨⟨22277044099630706,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12801189026680870,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23712389795634471,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13266971115981887,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29641 : CornerProof.Search := (.branch (1,3) .done .done)
def c29653 : Cut := ⟨29653,[(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-2719696793371279),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-2152720621883098,0)]⟩
def f29653 : AnnotatedLeaf := [⟨⟨22277044099630706,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12801189026680870,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23712389795634471,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨13266971115981887,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29653 : CornerProof.Search := (.branch (1,3) .done .done)
def c29658 : Cut := ⟨29658,[(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,10611356628042660),(0,2719696793371278),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29658 : AnnotatedLeaf := [⟨⟨146203345239684,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29488924465237976,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20335770743180156,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨22086695484270118,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t29658 : CornerProof.Search := (.branch (1,3) .done .done)
def c29700 : Cut := ⟨29700,[(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29700 : AnnotatedLeaf := [⟨⟨18122841369456581,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7869854512294917,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19748643140780339,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26316255015396096,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29700 : CornerProof.Search := (.branch (2,0) .done .done)
def c29758 : Cut := ⟨29758,[(56593902016227524,61310060517579817),(318340698841279812,321877817717294032),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f29758 : AnnotatedLeaf := [⟨⟨16564764585214032,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨17623694740618558,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11137617258635815,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26731517453459528,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29758 : CornerProof.Search := (.branch (1,0) .done .done)
def c29776 : Cut := ⟨29776,[(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,4079545190056917),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29776 : AnnotatedLeaf := [⟨⟨24202504077117433,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11754687725383976,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨747619731882466,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35352782503544059,[0, 9, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t29776 : CornerProof.Search := (.branch (1,1) .done .done)
def c29815 : Cut := ⟨29815,[(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(3537118876014220,10611356628042660),(13598483966856391,14958332363542030),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]⟩
def f29815 : AnnotatedLeaf := [⟨⟨8504222188319101,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨18107960323366244,[0, 9, 2, 10, 3, 1, 4, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14329561004530006,[0, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31115850521712583,[0, 9, 7, 10, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t29815 : CornerProof.Search := (.branch (1,0) .done .done)
def c29816 : Cut := ⟨29816,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(1359848396685639,4079545190056917),(-2152720621883098,0)]⟩
def f29816 : AnnotatedLeaf := [⟨⟨29685491355331431,[0, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12307707061482951,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5127630929760314,[0, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24936764691353237,[0, 9, 6, 2, 7, 10, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t29816 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c29641,c29653,c29658,c29700,c29758,c29776,c29815,c29816]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29641,t29641,c29641.box),(f29653,t29653,c29653.box),(f29658,t29658,c29658.box),(f29700,t29700,c29700.box),(f29758,t29758,c29758.box),(f29776,t29776,c29776.box),(f29815,t29815,c29815.box),(f29816,t29816,c29816.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29641 : FifthStrict.CornerKernel.rawCheck f29641 t29641 c29641.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29641 : StrictCut c29641 := physical c29641 f29641 t29641 check29641
theorem check29653 : FifthStrict.CornerKernel.rawCheck f29653 t29653 c29653.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29653 : StrictCut c29653 := physical c29653 f29653 t29653 check29653
theorem check29658 : FifthStrict.CornerKernel.rawCheck f29658 t29658 c29658.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29658 : StrictCut c29658 := physical c29658 f29658 t29658 check29658
theorem check29700 : FifthStrict.CornerKernel.rawCheck f29700 t29700 c29700.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29700 : StrictCut c29700 := physical c29700 f29700 t29700 check29700
theorem check29758 : FifthStrict.CornerKernel.rawCheck f29758 t29758 c29758.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29758 : StrictCut c29758 := physical c29758 f29758 t29758 check29758
theorem check29776 : FifthStrict.CornerKernel.rawCheck f29776 t29776 c29776.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29776 : StrictCut c29776 := physical c29776 f29776 t29776 check29776
theorem check29815 : FifthStrict.CornerKernel.rawCheck f29815 t29815 c29815.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29815 : StrictCut c29815 := physical c29815 f29815 t29815 check29815
theorem check29816 : FifthStrict.CornerKernel.rawCheck f29816 t29816 c29816.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29816 : StrictCut c29816 := physical c29816 f29816 t29816 check29816
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29641
  · exact area29653
  · exact area29658
  · exact area29700
  · exact area29758
  · exact area29776
  · exact area29815
  · exact area29816
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0128
