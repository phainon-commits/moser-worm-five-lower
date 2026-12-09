import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0732
def c6924 : Cut := ⟨6924,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f6924 : AnnotatedLeaf := [⟨⟨22791801141525917,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨220700737207939,[0, 9, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18803397386798324,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24267270307329851,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨5974424465065903,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t6924 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))
def c7195 : Cut := ⟨7195,[(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f7195 : AnnotatedLeaf := [⟨⟨14626520437623472,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨11216842133322320,[7, 0, 9, 8, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨15253274364146420,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨20457513469123345,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10503443633712376,[7, 0, 9, 8, 5, 10, 1, 4]⟩,.terminal⟩]
def t7195 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (0,0) (.branch (2,0) .done .done) .done) .done))
def c7464 : Cut := ⟨7464,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f7464 : AnnotatedLeaf := [⟨⟨2878680561573702,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10923538398147180,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14660582566728359,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13862935192860399,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29731857318618294,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t7464 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (1,1) .done (.branch (2,3) .done .done)) .done) .done)
def c7868 : Cut := ⟨7868,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f7868 : AnnotatedLeaf := [⟨⟨5031468994684258,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14359533735417586,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨33491668117527425,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1377726931979289,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨17797196258319376,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t7868 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)))
def c7876 : Cut := ⟨7876,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7876 : AnnotatedLeaf := [⟨⟨5031468994684258,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14359533735417586,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33491668117527425,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1377726931979289,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17797196258319376,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t7876 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,1) (.branch (0,0) .done .done) .done)))
def c7896 : Cut := ⟨7896,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7896 : AnnotatedLeaf := [⟨⟨12666104660084495,[2, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24513325133005056,[2, 7, 10, 1, 4, 6, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10290164025766645,[2, 7, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6512206784047787,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18075793435023950,[5, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t7896 : CornerProof.Search := (.branch (0,0) (.branch (1,1) .done .done) (.branch (1,0) .done (.branch (2,3) .done .done)))
def c7980 : Cut := ⟨7980,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7980 : AnnotatedLeaf := [⟨⟨15619840352216614,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12981869912908867,[6, 2, 7, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨8859452652156000,[4, 0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10212079400738361,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨24384351719908092,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t7980 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,1) (.branch (2,3) .done .done) .done) .done))
def c8289 : Cut := ⟨8289,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8289 : AnnotatedLeaf := [⟨⟨8181003102641771,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4431743726970023,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5654975718412987,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨16073473691351498,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37716397798551654,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8289 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done .done))))
def cuts : List Cut := [c6924,c7195,c7464,c7868,c7876,c7896,c7980,c8289]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6924,t6924,c6924.box),(f7195,t7195,c7195.box),(f7464,t7464,c7464.box),(f7868,t7868,c7868.box),(f7876,t7876,c7876.box),(f7896,t7896,c7896.box),(f7980,t7980,c7980.box),(f8289,t8289,c8289.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6924 : FifthStrict.CornerKernel.rawCheck f6924 t6924 c6924.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6924 : StrictCut c6924 := physical c6924 f6924 t6924 check6924
theorem check7195 : FifthStrict.CornerKernel.rawCheck f7195 t7195 c7195.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7195 : StrictCut c7195 := physical c7195 f7195 t7195 check7195
theorem check7464 : FifthStrict.CornerKernel.rawCheck f7464 t7464 c7464.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7464 : StrictCut c7464 := physical c7464 f7464 t7464 check7464
theorem check7868 : FifthStrict.CornerKernel.rawCheck f7868 t7868 c7868.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7868 : StrictCut c7868 := physical c7868 f7868 t7868 check7868
theorem check7876 : FifthStrict.CornerKernel.rawCheck f7876 t7876 c7876.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7876 : StrictCut c7876 := physical c7876 f7876 t7876 check7876
theorem check7896 : FifthStrict.CornerKernel.rawCheck f7896 t7896 c7896.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7896 : StrictCut c7896 := physical c7896 f7896 t7896 check7896
theorem check7980 : FifthStrict.CornerKernel.rawCheck f7980 t7980 c7980.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7980 : StrictCut c7980 := physical c7980 f7980 t7980 check7980
theorem check8289 : FifthStrict.CornerKernel.rawCheck f8289 t8289 c8289.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8289 : StrictCut c8289 := physical c8289 f8289 t8289 check8289
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6924
  · exact area7195
  · exact area7464
  · exact area7868
  · exact area7876
  · exact area7896
  · exact area7980
  · exact area8289
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0732
