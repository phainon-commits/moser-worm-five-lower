import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0158
def c952 : Cut := ⟨952,[(66026219018932111,66615738831601147),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]⟩
def f952 : AnnotatedLeaf := [⟨⟨31857901368769792,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨20534977643342336,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14894355387534848,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨4770359638280960,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩]
def t952 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done))
def c980 : Cut := ⟨980,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-2719696793371279,-2379734694199870),(0,134545038867693)]⟩
def f980 : AnnotatedLeaf := [⟨⟨26578085365950976,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6199096392628992,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21886463978057216,[0, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17393948301290752,[12, 0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t980 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (1,3) (.branch (2,3) .done .done) .done) .done) .done)
def c1442 : Cut := ⟨1442,[(69563337894946331,70742377520284405),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f1442 : AnnotatedLeaf := [⟨⟨14039444874667776,[6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40873992940577024,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15689924153038848,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1454232069644288,[0, 6, 2, 1, 4]⟩,.terminal⟩]
def t1442 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,0) .done (.branch (0,1) .done .done)) .done))
def c2221 : Cut := ⟨2221,[(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,5305678314021330),(3569602041299802,3739583090885507),(-7534522176590841,-6458161865649292),(-1444838921478493,-1359848396685640),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f2221 : AnnotatedLeaf := [⟨⟨12365179436184064,[2, 1, 3, 8, 4, 5, 0, 6]⟩,.terminal⟩,⟨⟨11210772006847744,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨46977029070050560,[2, 1, 4, 5, 0, 6]⟩,.terminal⟩,⟨⟨1504613524845568,[2, 1, 8, 4, 5, 0, 6]⟩,.terminal⟩]
def t2221 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done)
def c2276 : Cut := ⟨2276,[(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(1150253932475562,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,16626889184029021),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f2276 : AnnotatedLeaf := [⟨⟨41306870362825216,[4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656275825909760,[9, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨5282248185053184,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1812199664139776,[9, 1, 4, 12, 0]⟩,.terminal⟩]
def t2276 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (0,3) (.branch (2,3) .done .done) .done) .done))
def c2279 : Cut := ⟨2279,[(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(510213162072773,8610882487532388),(0,5439393586742556),(8610882487532388,14555448087068826),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f2279 : AnnotatedLeaf := [⟨⟨41306870362825216,[4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656275825909760,[9, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨5282248185053184,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1812199664139776,[9, 1, 4, 12, 0]⟩,.terminal⟩]
def t2279 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (0,3) (.branch (2,3) .done .done) .done) .done))
def c2280 : Cut := ⟨2280,[(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(510213162072773,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,14627492710739827),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f2280 : AnnotatedLeaf := [⟨⟨41306870362825216,[4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656275825909760,[9, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨5282248185053184,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1812199664139776,[9, 1, 4, 12, 0]⟩,.terminal⟩]
def t2280 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (0,3) (.branch (2,3) .done .done) .done) .done))
def c2543 : Cut := ⟨2543,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f2543 : AnnotatedLeaf := [⟨⟨55022743788356608,[6, 4, 7, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨3259659996451840,[4, 0, 8, 5, 3, 1, 6]⟩,.terminal⟩,⟨⟨11038933567939840,[6, 4, 7, 0, 2, 3, 1]⟩,.terminal⟩,⟨⟨2736256685179648,[6, 4, 7, 0, 2, 8, 3, 1]⟩,.terminal⟩]
def t2543 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (0,0) .done (.branch (1,0) .done .done))))
def cuts : List Cut := [c952,c980,c1442,c2221,c2276,c2279,c2280,c2543]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f952,t952,c952.box),(f980,t980,c980.box),(f1442,t1442,c1442.box),(f2221,t2221,c2221.box),(f2276,t2276,c2276.box),(f2279,t2279,c2279.box),(f2280,t2280,c2280.box),(f2543,t2543,c2543.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check952 : FifthStrict.CornerKernel.rawCheck f952 t952 c952.box = true := check_of_batch batchCheckOK 0 rfl
theorem area952 : StrictCut c952 := physical c952 f952 t952 check952
theorem check980 : FifthStrict.CornerKernel.rawCheck f980 t980 c980.box = true := check_of_batch batchCheckOK 1 rfl
theorem area980 : StrictCut c980 := physical c980 f980 t980 check980
theorem check1442 : FifthStrict.CornerKernel.rawCheck f1442 t1442 c1442.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1442 : StrictCut c1442 := physical c1442 f1442 t1442 check1442
theorem check2221 : FifthStrict.CornerKernel.rawCheck f2221 t2221 c2221.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2221 : StrictCut c2221 := physical c2221 f2221 t2221 check2221
theorem check2276 : FifthStrict.CornerKernel.rawCheck f2276 t2276 c2276.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2276 : StrictCut c2276 := physical c2276 f2276 t2276 check2276
theorem check2279 : FifthStrict.CornerKernel.rawCheck f2279 t2279 c2279.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2279 : StrictCut c2279 := physical c2279 f2279 t2279 check2279
theorem check2280 : FifthStrict.CornerKernel.rawCheck f2280 t2280 c2280.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2280 : StrictCut c2280 := physical c2280 f2280 t2280 check2280
theorem check2543 : FifthStrict.CornerKernel.rawCheck f2543 t2543 c2543.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2543 : StrictCut c2543 := physical c2543 f2543 t2543 check2543
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area952
  · exact area980
  · exact area1442
  · exact area2221
  · exact area2276
  · exact area2279
  · exact area2280
  · exact area2543
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0158
