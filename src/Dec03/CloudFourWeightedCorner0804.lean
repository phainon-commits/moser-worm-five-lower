import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0804
def c29290 : Cut := ⟨29290,[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(10763603109415485,11839963420357033),(-3059658892542689,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f29290 : AnnotatedLeaf := [⟨⟨63449869186223883,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8607724851704052,[0, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t29290 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (1,3) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done))
def c29759 : Cut := ⟨29759,[(56593902016227524,61310060517579817),(318340698841279812,321877817717294032),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f29759 : AnnotatedLeaf := [⟨⟨44278469991736565,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨27779124046191370,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29759 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (1,0) .done .done)))) .done)
def c29788 : Cut := ⟨29788,[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7523854770369465,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f29788 : AnnotatedLeaf := [⟨⟨38759962571059916,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33297631466868019,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29788 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done (.branch (2,0) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)) .done)
def c29891 : Cut := ⟨29891,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-6458161865649292,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f29891 : AnnotatedLeaf := [⟨⟨30646344135663716,[0, 2, 12, 1, 8, 5, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨41411249902264219,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29891 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (1,3) (.branch (2,0) .done .done) .done))))
def c29960 : Cut := ⟨29960,[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f29960 : AnnotatedLeaf := [⟨⟨41800312199135460,[4, 0, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30257281838792475,[6, 2, 1, 11, 8, 5, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t29960 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)) .done)
def c30321 : Cut := ⟨30321,[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30321 : AnnotatedLeaf := [⟨⟨31299937282180377,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨40757656755747558,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30321 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (0,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)) .done)
def c30330 : Cut := ⟨30330,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-12916323731298583,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f30330 : AnnotatedLeaf := [⟨⟨36880414666075207,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨35177179371852728,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30330 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (2,0) .done .done)) .done)) .done)
def c30633 : Cut := ⟨30633,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(7534522176590839,8072702332061613),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4269735985344461)]⟩
def f30633 : AnnotatedLeaf := [⟨⟨11371767834001310,[9, 8, 3, 10, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨60685826203926625,[7, 0, 2, 3, 10, 1, 11, 4]⟩,.terminal⟩]
def t30633 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,1) (.branch (0,0) .done .done) .done))) .done)
def cuts : List Cut := [c29290,c29759,c29788,c29891,c29960,c30321,c30330,c30633]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29290,t29290,c29290.box),(f29759,t29759,c29759.box),(f29788,t29788,c29788.box),(f29891,t29891,c29891.box),(f29960,t29960,c29960.box),(f30321,t30321,c30321.box),(f30330,t30330,c30330.box),(f30633,t30633,c30633.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29290 : FifthStrict.CornerKernel.rawCheck f29290 t29290 c29290.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29290 : StrictCut c29290 := physical c29290 f29290 t29290 check29290
theorem check29759 : FifthStrict.CornerKernel.rawCheck f29759 t29759 c29759.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29759 : StrictCut c29759 := physical c29759 f29759 t29759 check29759
theorem check29788 : FifthStrict.CornerKernel.rawCheck f29788 t29788 c29788.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29788 : StrictCut c29788 := physical c29788 f29788 t29788 check29788
theorem check29891 : FifthStrict.CornerKernel.rawCheck f29891 t29891 c29891.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29891 : StrictCut c29891 := physical c29891 f29891 t29891 check29891
theorem check29960 : FifthStrict.CornerKernel.rawCheck f29960 t29960 c29960.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29960 : StrictCut c29960 := physical c29960 f29960 t29960 check29960
theorem check30321 : FifthStrict.CornerKernel.rawCheck f30321 t30321 c30321.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30321 : StrictCut c30321 := physical c30321 f30321 t30321 check30321
theorem check30330 : FifthStrict.CornerKernel.rawCheck f30330 t30330 c30330.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30330 : StrictCut c30330 := physical c30330 f30330 t30330 check30330
theorem check30633 : FifthStrict.CornerKernel.rawCheck f30633 t30633 c30633.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30633 : StrictCut c30633 := physical c30633 f30633 t30633 check30633
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29290
  · exact area29759
  · exact area29788
  · exact area29891
  · exact area29960
  · exact area30321
  · exact area30330
  · exact area30633
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0804
