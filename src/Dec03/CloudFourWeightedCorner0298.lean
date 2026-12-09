import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0298
def c32825 : Cut := ⟨32825,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-1019886297514230),(-2152720621883098,-1076360310941549)]⟩
def f32825 : AnnotatedLeaf := [⟨⟨15591335953282278,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15202928155537684,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨41263329929107973,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t32825 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c32892 : Cut := ⟨32892,[(0,9432317002704587),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4230288776064338),(-21757574346970227,-10878787173485114),(752397294482368,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]⟩
def f32892 : AnnotatedLeaf := [⟨⟨41666544584012094,[4, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11952506345479883,[4, 0, 9, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18438543108435957,[5, 9, 3, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t32892 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) .done .done))
def c33118 : Cut := ⟨33118,[(64847179393594037,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33118 : AnnotatedLeaf := [⟨⟨34633589060163992,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10295012863617216,[0, 9, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27128992114146727,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t33118 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c33137 : Cut := ⟨33137,[(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,16318180760227669),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f33137 : AnnotatedLeaf := [⟨⟨29414888169593730,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14907062787801558,[0, 9, 2, 7, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27735643080532646,[0, 6, 2, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t33137 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
def c33138 : Cut := ⟨33138,[(56593902016227524,75458536021636699),(309497901651244261,311266461089251372),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33138 : AnnotatedLeaf := [⟨⟨9524612483667629,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨1046855464371590,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨61486126089888716,[0, 2, 1, 3, 4]⟩,.terminal⟩]
def t33138 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def c33372 : Cut := ⟨33372,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f33372 : AnnotatedLeaf := [⟨⟨1185418325411029,[2, 7, 1, 4, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7929434677477397,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨62942741035039508,[4, 9, 6, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t33372 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
def c33417 : Cut := ⟨33417,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f33417 : AnnotatedLeaf := [⟨⟨7630570986275725,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31351109991392728,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33075913060259482,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33417 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
def c33464 : Cut := ⟨33464,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9031649116974001),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f33464 : AnnotatedLeaf := [⟨⟨23608798141120882,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37977245386561427,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10471550510245625,[2, 7, 10, 1, 11, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩]
def t33464 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c32825,c32892,c33118,c33137,c33138,c33372,c33417,c33464]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32825,t32825,c32825.box),(f32892,t32892,c32892.box),(f33118,t33118,c33118.box),(f33137,t33137,c33137.box),(f33138,t33138,c33138.box),(f33372,t33372,c33372.box),(f33417,t33417,c33417.box),(f33464,t33464,c33464.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32825 : FifthStrict.CornerKernel.rawCheck f32825 t32825 c32825.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32825 : StrictCut c32825 := physical c32825 f32825 t32825 check32825
theorem check32892 : FifthStrict.CornerKernel.rawCheck f32892 t32892 c32892.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32892 : StrictCut c32892 := physical c32892 f32892 t32892 check32892
theorem check33118 : FifthStrict.CornerKernel.rawCheck f33118 t33118 c33118.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33118 : StrictCut c33118 := physical c33118 f33118 t33118 check33118
theorem check33137 : FifthStrict.CornerKernel.rawCheck f33137 t33137 c33137.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33137 : StrictCut c33137 := physical c33137 f33137 t33137 check33137
theorem check33138 : FifthStrict.CornerKernel.rawCheck f33138 t33138 c33138.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33138 : StrictCut c33138 := physical c33138 f33138 t33138 check33138
theorem check33372 : FifthStrict.CornerKernel.rawCheck f33372 t33372 c33372.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33372 : StrictCut c33372 := physical c33372 f33372 t33372 check33372
theorem check33417 : FifthStrict.CornerKernel.rawCheck f33417 t33417 c33417.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33417 : StrictCut c33417 := physical c33417 f33417 t33417 check33417
theorem check33464 : FifthStrict.CornerKernel.rawCheck f33464 t33464 c33464.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33464 : StrictCut c33464 := physical c33464 f33464 t33464 check33464
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32825
  · exact area32892
  · exact area33118
  · exact area33137
  · exact area33138
  · exact area33372
  · exact area33417
  · exact area33464
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0298
