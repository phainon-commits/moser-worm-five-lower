import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0054
def c18040 : Cut := ⟨18040,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18040 : AnnotatedLeaf := [⟨⟨26196892187333021,[4, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨39314687366294581,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6546014484300333,[0, 9, 2, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t18040 : CornerProof.Search := (.branch (1,0) .done .done)
def c18070 : Cut := ⟨18070,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-8610882487532389,0)]⟩
def f18070 : AnnotatedLeaf := [⟨⟨3069486764743126,[0, 11, 2, 12, 1, 7]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨38041501160777680,[0, 5, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨30946606112407129,[0, 11, 5, 1, 7, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t18070 : CornerProof.Search := (.branch (2,3) .done .done)
def c18162 : Cut := ⟨18162,[(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,11723541406821835),(-21757574346970227,-16318180760227671),(5103518729412966,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f18162 : AnnotatedLeaf := [⟨⟨5932520308001868,[2, 10, 1, 4, 7]⟩,.terminal⟩,⟨⟨26348121693725835,[2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39776952036200231,[2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t18162 : CornerProof.Search := (.branch (1,0) .done .done)
def c18252 : Cut := ⟨18252,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f18252 : AnnotatedLeaf := [⟨⟨34772195445175648,[5, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3394672886803505,[4, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨33890725705948781,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t18252 : CornerProof.Search := (.branch (1,3) .done .done)
def c18456 : Cut := ⟨18456,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f18456 : AnnotatedLeaf := [⟨⟨28772113864946224,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19120377806222446,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24165102366759264,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t18456 : CornerProof.Search := (.branch (1,0) .done .done)
def c18466 : Cut := ⟨18466,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f18466 : AnnotatedLeaf := [⟨⟨38122751430317403,[0, 6, 2, 7, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14057793338657763,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19877049268952769,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t18466 : CornerProof.Search := (.branch (1,3) .done .done)
def c18573 : Cut := ⟨18573,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18573 : AnnotatedLeaf := [⟨⟨45976320782244561,[0, 6, 2, 10, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11598517734171139,[2, 10, 11, 5, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨14482755521512235,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t18573 : CornerProof.Search := (.branch (2,0) .done .done)
def c18617 : Cut := ⟨18617,[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12804656077818006,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f18617 : AnnotatedLeaf := [⟨⟨30453967683858985,[5, 9, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨773640450439142,[2, 10, 1, 5, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40829985903629807,[2, 7, 1, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t18617 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c18040,c18070,c18162,c18252,c18456,c18466,c18573,c18617]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18040,t18040,c18040.box),(f18070,t18070,c18070.box),(f18162,t18162,c18162.box),(f18252,t18252,c18252.box),(f18456,t18456,c18456.box),(f18466,t18466,c18466.box),(f18573,t18573,c18573.box),(f18617,t18617,c18617.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18040 : FifthStrict.CornerKernel.rawCheck f18040 t18040 c18040.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18040 : StrictCut c18040 := physical c18040 f18040 t18040 check18040
theorem check18070 : FifthStrict.CornerKernel.rawCheck f18070 t18070 c18070.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18070 : StrictCut c18070 := physical c18070 f18070 t18070 check18070
theorem check18162 : FifthStrict.CornerKernel.rawCheck f18162 t18162 c18162.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18162 : StrictCut c18162 := physical c18162 f18162 t18162 check18162
theorem check18252 : FifthStrict.CornerKernel.rawCheck f18252 t18252 c18252.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18252 : StrictCut c18252 := physical c18252 f18252 t18252 check18252
theorem check18456 : FifthStrict.CornerKernel.rawCheck f18456 t18456 c18456.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18456 : StrictCut c18456 := physical c18456 f18456 t18456 check18456
theorem check18466 : FifthStrict.CornerKernel.rawCheck f18466 t18466 c18466.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18466 : StrictCut c18466 := physical c18466 f18466 t18466 check18466
theorem check18573 : FifthStrict.CornerKernel.rawCheck f18573 t18573 c18573.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18573 : StrictCut c18573 := physical c18573 f18573 t18573 check18573
theorem check18617 : FifthStrict.CornerKernel.rawCheck f18617 t18617 c18617.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18617 : StrictCut c18617 := physical c18617 f18617 t18617 check18617
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18040
  · exact area18070
  · exact area18162
  · exact area18252
  · exact area18456
  · exact area18466
  · exact area18573
  · exact area18617
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0054
