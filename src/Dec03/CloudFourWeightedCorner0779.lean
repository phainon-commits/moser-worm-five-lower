import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0779
def c29583 : Cut := ⟨29583,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,538180155470774)]⟩
def f29583 : AnnotatedLeaf := [⟨⟨19603354638900764,[2, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7970998370339037,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24390206975884426,[2, 7, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4212481615195308,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12042883441832956,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3837668995775443,[2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t29583 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done)
def c29585 : Cut := ⟨29585,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1614540466412324,-1076360310941549)]⟩
def f29585 : AnnotatedLeaf := [⟨⟨11744276123621436,[9, 2, 7, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨190895122240466,[9, 2, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨9663778972357742,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14482066939143608,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26338301324522376,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9638275556042304,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,.terminal⟩]
def t29585 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done)
def c29636 : Cut := ⟨29636,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]⟩
def f29636 : AnnotatedLeaf := [⟨⟨18473993733758904,[2, 1, 11, 8, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10888287967259014,[4, 12, 0, 2, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨9802852290578764,[2, 7, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16572648983038474,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5643307282440261,[2, 10, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10676503780852516,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29636 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (2,3) (.branch (0,0) .done .done) .done) .done) .done)
def c30367 : Cut := ⟨30367,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f30367 : AnnotatedLeaf := [⟨⟨1197982287494918,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2162672782263378,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22324019359608734,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2080045636299406,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15482533078085334,[0, 9, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨28810340894176162,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t30367 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) (.branch (1,1) .done .done) (.branch (1,1) .done .done)))
def c30452 : Cut := ⟨30452,[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f30452 : AnnotatedLeaf := [⟨⟨953520703012622,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10678763136034812,[2, 10, 1, 7, 0, 9, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9122271260129619,[2, 6, 10, 1, 7, 0, 9, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3133112824511969,[2, 1, 7, 0, 9, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12665605084785530,[4, 5, 6, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35504321029453381,[5, 6, 10, 1, 11, 7, 4, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30452 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (0,0) .done (.branch (2,3) .done .done)) .done))
def c30686 : Cut := ⟨30686,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f30686 : AnnotatedLeaf := [⟨⟨20309010910319302,[0, 2, 5, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9739860478619530,[0, 2, 8, 5, 10, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨12323772878534459,[4, 7, 9, 1, 6]⟩,.terminal⟩,⟨⟨7326720613406818,[4, 0, 2, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14772664551374654,[0, 2, 8, 3, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨7585564605673170,[4, 0, 8, 5, 1, 6]⟩,.terminal⟩]
def t30686 : CornerProof.Search := (.branch (0,3) (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done)
def c30945 : Cut := ⟨30945,[(0,4716158501352293),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,11377488414334388),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]⟩
def f30945 : AnnotatedLeaf := [⟨⟨808216853819037,[0, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10566811802485271,[0, 5, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨20590215454879534,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16154472031468990,[4, 0, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18639520980018318,[0, 2, 3, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5298356915256783,[0, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t30945 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (0,3) (.branch (2,0) .done .done) .done)) .done)
def c31036 : Cut := ⟨31036,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-2719696793371279),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31036 : AnnotatedLeaf := [⟨⟨12338303424149092,[0, 9, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11610778250128320,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16538123507065800,[4, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1509425296678565,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22668426484246354,[0, 9, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7392537075659802,[2, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t31036 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done)))
def cuts : List Cut := [c29583,c29585,c29636,c30367,c30452,c30686,c30945,c31036]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29583,t29583,c29583.box),(f29585,t29585,c29585.box),(f29636,t29636,c29636.box),(f30367,t30367,c30367.box),(f30452,t30452,c30452.box),(f30686,t30686,c30686.box),(f30945,t30945,c30945.box),(f31036,t31036,c31036.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29583 : FifthStrict.CornerKernel.rawCheck f29583 t29583 c29583.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29583 : StrictCut c29583 := physical c29583 f29583 t29583 check29583
theorem check29585 : FifthStrict.CornerKernel.rawCheck f29585 t29585 c29585.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29585 : StrictCut c29585 := physical c29585 f29585 t29585 check29585
theorem check29636 : FifthStrict.CornerKernel.rawCheck f29636 t29636 c29636.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29636 : StrictCut c29636 := physical c29636 f29636 t29636 check29636
theorem check30367 : FifthStrict.CornerKernel.rawCheck f30367 t30367 c30367.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30367 : StrictCut c30367 := physical c30367 f30367 t30367 check30367
theorem check30452 : FifthStrict.CornerKernel.rawCheck f30452 t30452 c30452.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30452 : StrictCut c30452 := physical c30452 f30452 t30452 check30452
theorem check30686 : FifthStrict.CornerKernel.rawCheck f30686 t30686 c30686.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30686 : StrictCut c30686 := physical c30686 f30686 t30686 check30686
theorem check30945 : FifthStrict.CornerKernel.rawCheck f30945 t30945 c30945.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30945 : StrictCut c30945 := physical c30945 f30945 t30945 check30945
theorem check31036 : FifthStrict.CornerKernel.rawCheck f31036 t31036 c31036.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31036 : StrictCut c31036 := physical c31036 f31036 t31036 check31036
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29583
  · exact area29585
  · exact area29636
  · exact area30367
  · exact area30452
  · exact area30686
  · exact area30945
  · exact area31036
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0779
