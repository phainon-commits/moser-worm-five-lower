import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1014
def c18536 : Cut := ⟨18536,[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-11119410538407847,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f18536 : AnnotatedLeaf := [⟨⟨30040090162298995,[2, 7, 10, 11, 1, 5, 0, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨42017503875628940,[0, 9, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18536 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)) .done))) .done)
def c20812 : Cut := ⟨20812,[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]⟩
def f20812 : AnnotatedLeaf := [⟨⟨48312439654284419,[0, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23745154383643516,[2, 7, 10, 1, 11, 12, 0]⟩,(.rotate 5 .terminal)⟩]
def t20812 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) (.branch (2,1) (.branch (2,3) .done (.branch (1,3) (.branch (2,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done)) .done) .done))
def c27749 : Cut := ⟨27749,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f27749 : AnnotatedLeaf := [⟨⟨53575929773283693,[9, 2, 3, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18481664264644242,[9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t27749 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (2,1) (.branch (1,0) (.branch (1,1) (.branch (0,0) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done) .done) .done)))
def c28369 : Cut := ⟨28369,[(63668139768255964,66026219018932111),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098)]⟩
def f28369 : AnnotatedLeaf := [⟨⟨16684443313769370,[4, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨55373150724158565,[6, 7, 10, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t28369 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,0) .done .done)))) .done)) .done))
def c30980 : Cut := ⟨30980,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-19037877553598949,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]⟩
def f30980 : AnnotatedLeaf := [⟨⟨48430469560972980,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨23627124476954955,[4, 0, 2, 7, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t30980 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,0) (.branch (1,1) .done (.branch (0,3) (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done)) .done)) .done)) .done)
def c31308 : Cut := ⟨31308,[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(5439393586742556,6119317785085375),(-5381801554707744,-4843621399236970),(-339962099171410,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1614540466412324,-538180155470775)]⟩
def f31308 : AnnotatedLeaf := [⟨⟨35939170774693276,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36118423263234659,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t31308 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (2,1) .done (.branch (0,0) (.branch (1,3) .done (.branch (1,0) .done (.branch (2,3) .done .done))) .done)) .done) .done))
def c31740 : Cut := ⟨31740,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f31740 : AnnotatedLeaf := [⟨⟨38639764811654724,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33417829226273211,[4, 0, 6, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t31740 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (2,0) (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,1) .done (.branch (0,1) .done .done)))) .done) .done) .done) .done)
def c33378 : Cut := ⟨33378,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12458852404605930,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f33378 : AnnotatedLeaf := [⟨⟨54023655886843469,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18033938151084466,[0, 9, 2, 7, 1, 8, 4]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def t33378 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done (.branch (0,1) (.branch (1,0) (.branch (0,3) .done (.branch (2,3) .done (.branch (2,0) .done (.branch (0,0) .done .done)))) .done) .done)))
def cuts : List Cut := [c18536,c20812,c27749,c28369,c30980,c31308,c31740,c33378]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18536,t18536,c18536.box),(f20812,t20812,c20812.box),(f27749,t27749,c27749.box),(f28369,t28369,c28369.box),(f30980,t30980,c30980.box),(f31308,t31308,c31308.box),(f31740,t31740,c31740.box),(f33378,t33378,c33378.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18536 : FifthStrict.CornerKernel.rawCheck f18536 t18536 c18536.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18536 : StrictCut c18536 := physical c18536 f18536 t18536 check18536
theorem check20812 : FifthStrict.CornerKernel.rawCheck f20812 t20812 c20812.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20812 : StrictCut c20812 := physical c20812 f20812 t20812 check20812
theorem check27749 : FifthStrict.CornerKernel.rawCheck f27749 t27749 c27749.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27749 : StrictCut c27749 := physical c27749 f27749 t27749 check27749
theorem check28369 : FifthStrict.CornerKernel.rawCheck f28369 t28369 c28369.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28369 : StrictCut c28369 := physical c28369 f28369 t28369 check28369
theorem check30980 : FifthStrict.CornerKernel.rawCheck f30980 t30980 c30980.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30980 : StrictCut c30980 := physical c30980 f30980 t30980 check30980
theorem check31308 : FifthStrict.CornerKernel.rawCheck f31308 t31308 c31308.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31308 : StrictCut c31308 := physical c31308 f31308 t31308 check31308
theorem check31740 : FifthStrict.CornerKernel.rawCheck f31740 t31740 c31740.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31740 : StrictCut c31740 := physical c31740 f31740 t31740 check31740
theorem check33378 : FifthStrict.CornerKernel.rawCheck f33378 t33378 c33378.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33378 : StrictCut c33378 := physical c33378 f33378 t33378 check33378
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18536
  · exact area20812
  · exact area27749
  · exact area28369
  · exact area30980
  · exact area31308
  · exact area31740
  · exact area33378
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1014
