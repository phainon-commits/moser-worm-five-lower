import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0928
def c31037 : Cut := ⟨31037,[(62489100142917890,63668139768255964),(334257733783343802,337794852659358022),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3059658892542689,-2719696793371279),(-538180155470775,0)]⟩
def f31037 : AnnotatedLeaf := [⟨⟨15102889300698136,[0, 9, 6, 2, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29242722804241466,[0, 9, 6, 2, 10, 1, 3, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27711981932988333,[0, 9, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t31037 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (2,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)) .done) .done)
def c31160 : Cut := ⟨31160,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f31160 : AnnotatedLeaf := [⟨⟨28315839587321569,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28145399670302991,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15596354780303375,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31160 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (0,3) (.branch (1,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done)) .done)
def c31208 : Cut := ⟨31208,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4703550803914461),(-1359848396685640,0),(0,1076360310941548)]⟩
def f31208 : AnnotatedLeaf := [⟨⟨20859278099530871,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16180209434972479,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35018106503424585,[12, 0, 6, 2, 1, 4]⟩,(.rotate 4 .terminal)⟩]
def t31208 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (2,0) .done .done)))) .done))
def c31407 : Cut := ⟨31407,[(66026219018932111,75458536021636699),(318340698841279812,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f31407 : AnnotatedLeaf := [⟨⟨19344852468515675,[0, 6, 2, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15692534631462926,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37020206937949333,[0, 2, 10, 1, 12]⟩,.terminal⟩]
def t31407 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (2,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) .done)))
def c31487 : Cut := ⟨31487,[(56593902016227524,66026219018932111),(321877817717294032,325414936593308252),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f31487 : AnnotatedLeaf := [⟨⟨31140686684707230,[11, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨15197817254507761,[11, 2, 12, 1, 4, 10]⟩,.terminal⟩,⟨⟨25719090098712943,[0, 6, 7, 1, 4, 10]⟩,.terminal⟩]
def t31487 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done (.branch (1,1) .done (.branch (2,3) (.branch (0,1) .done (.branch (1,3) .done .done)) .done))))
def c31930 : Cut := ⟨31930,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f31930 : AnnotatedLeaf := [⟨⟨6010833798238981,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨43437347244966573,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22609412994722380,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t31930 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (0,1) .done (.branch (0,3) .done (.branch (2,1) .done .done))) .done) .done))
def c32347 : Cut := ⟨32347,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(-12918559768513574,-12238635570170754),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f32347 : AnnotatedLeaf := [⟨⟨33771533077922823,[7, 0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨265824787861558,[4, 7, 0, 2, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨38020236172143553,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32347 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (2,1) (.branch (0,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done)) .done) .done) .done)
def c32564 : Cut := ⟨32564,[(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]⟩
def f32564 : AnnotatedLeaf := [⟨⟨29659660767879401,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13772482434213610,[12, 0, 8, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨28625450835834924,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t32564 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (1,3) (.branch (0,1) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done) .done))
def cuts : List Cut := [c31037,c31160,c31208,c31407,c31487,c31930,c32347,c32564]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31037,t31037,c31037.box),(f31160,t31160,c31160.box),(f31208,t31208,c31208.box),(f31407,t31407,c31407.box),(f31487,t31487,c31487.box),(f31930,t31930,c31930.box),(f32347,t32347,c32347.box),(f32564,t32564,c32564.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31037 : FifthStrict.CornerKernel.rawCheck f31037 t31037 c31037.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31037 : StrictCut c31037 := physical c31037 f31037 t31037 check31037
theorem check31160 : FifthStrict.CornerKernel.rawCheck f31160 t31160 c31160.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31160 : StrictCut c31160 := physical c31160 f31160 t31160 check31160
theorem check31208 : FifthStrict.CornerKernel.rawCheck f31208 t31208 c31208.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31208 : StrictCut c31208 := physical c31208 f31208 t31208 check31208
theorem check31407 : FifthStrict.CornerKernel.rawCheck f31407 t31407 c31407.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31407 : StrictCut c31407 := physical c31407 f31407 t31407 check31407
theorem check31487 : FifthStrict.CornerKernel.rawCheck f31487 t31487 c31487.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31487 : StrictCut c31487 := physical c31487 f31487 t31487 check31487
theorem check31930 : FifthStrict.CornerKernel.rawCheck f31930 t31930 c31930.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31930 : StrictCut c31930 := physical c31930 f31930 t31930 check31930
theorem check32347 : FifthStrict.CornerKernel.rawCheck f32347 t32347 c32347.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32347 : StrictCut c32347 := physical c32347 f32347 t32347 check32347
theorem check32564 : FifthStrict.CornerKernel.rawCheck f32564 t32564 c32564.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32564 : StrictCut c32564 := physical c32564 f32564 t32564 check32564
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31037
  · exact area31160
  · exact area31208
  · exact area31407
  · exact area31487
  · exact area31930
  · exact area32347
  · exact area32564
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0928
