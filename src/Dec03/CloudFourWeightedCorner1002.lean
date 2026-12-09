import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1002
def c29466 : Cut := ⟨29466,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f29466 : AnnotatedLeaf := [⟨⟨15566612704537489,[9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4200730678932385,[9, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24165409404167460,[9, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27531276907466334,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨593564342824266,[2, 1, 11, 5, 12, 9]⟩,.terminal⟩]
def t29466 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (1,2) (.branch (2,0) .done .done) .done)))) .done))
def c29657 : Cut := ⟨29657,[(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29657 : AnnotatedLeaf := [⟨⟨10746475246231927,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1626900363029360,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30146172445639082,[2, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21964330664659464,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7573715318368100,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29657 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (0,0) (.branch (2,1) .done (.branch (1,3) .done .done)) (.branch (1,0) .done (.branch (1,3) .done .done)))))
def c30328 : Cut := ⟨30328,[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,8159090380113834),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f30328 : AnnotatedLeaf := [⟨⟨17643473829606029,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15305904294083000,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9482062618503421,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6533781122445325,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23092372173290159,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t30328 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done (.branch (0,0) (.branch (2,1) .done (.branch (0,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done))) .done)) .done)
def c30532 : Cut := ⟨30532,[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(0,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30532 : AnnotatedLeaf := [⟨⟨13010149865447924,[0, 9, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2181815318809606,[0, 5, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16821101782662501,[0, 8, 2, 5, 1, 7, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14452538688308126,[0, 8, 5, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨25591988382699777,[0, 9, 5, 11, 7, 4, 12]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩]
def t30532 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done .done)) (.branch (0,3) .done (.branch (0,0) .done .done))) .done))
def c30536 : Cut := ⟨30536,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30536 : AnnotatedLeaf := [⟨⟨5629965669158985,[0, 9, 8, 2, 1, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨16739008477770018,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21692757006230878,[0, 8, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨8988052390095557,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19007810494672495,[0, 9, 5, 1, 7]⟩,.terminal⟩]
def t30536 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (0,3) (.branch (0,0) (.branch (2,2) (.branch (1,3) .done .done) .done) .done) .done))))
def c31133 : Cut := ⟨31133,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,-8159090380113836),(-4112262760485854,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f31133 : AnnotatedLeaf := [⟨⟨20208809565605199,[4, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨8861541385634378,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1016199930082440,[4, 0, 2, 7, 1]⟩,.terminal⟩,⟨⟨26129964733702623,[0, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15841078422903294,[0, 2, 7, 1, 5, 4]⟩,.terminal⟩]
def t31133 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (2,3) (.branch (1,3) (.branch (2,0) .done .done) (.branch (2,1) .done .done)) .done))) .done)
def c31199 : Cut := ⟨31199,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-538180155470775,0)]⟩
def f31199 : AnnotatedLeaf := [⟨⟨9338439088730125,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1546901085299731,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33727504048195709,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3399157538682801,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24045592277019568,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t31199 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,1) .done (.branch (2,0) (.branch (0,3) .done (.branch (1,3) (.branch (0,0) .done .done) .done)) .done)) .done) .done)
def c32250 : Cut := ⟨32250,[(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f32250 : AnnotatedLeaf := [⟨⟨14875305751347576,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24230692407213626,[0, 9, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨9669446868920131,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5127846304781047,[0, 9, 8, 5, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨18154302705665554,[0, 9, 2, 10, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩]
def t32250 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) (.branch (0,0) .done (.branch (2,1) .done (.branch (2,0) .done .done))) .done))) .done)
def cuts : List Cut := [c29466,c29657,c30328,c30532,c30536,c31133,c31199,c32250]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29466,t29466,c29466.box),(f29657,t29657,c29657.box),(f30328,t30328,c30328.box),(f30532,t30532,c30532.box),(f30536,t30536,c30536.box),(f31133,t31133,c31133.box),(f31199,t31199,c31199.box),(f32250,t32250,c32250.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29466 : FifthStrict.CornerKernel.rawCheck f29466 t29466 c29466.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29466 : StrictCut c29466 := physical c29466 f29466 t29466 check29466
theorem check29657 : FifthStrict.CornerKernel.rawCheck f29657 t29657 c29657.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29657 : StrictCut c29657 := physical c29657 f29657 t29657 check29657
theorem check30328 : FifthStrict.CornerKernel.rawCheck f30328 t30328 c30328.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30328 : StrictCut c30328 := physical c30328 f30328 t30328 check30328
theorem check30532 : FifthStrict.CornerKernel.rawCheck f30532 t30532 c30532.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30532 : StrictCut c30532 := physical c30532 f30532 t30532 check30532
theorem check30536 : FifthStrict.CornerKernel.rawCheck f30536 t30536 c30536.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30536 : StrictCut c30536 := physical c30536 f30536 t30536 check30536
theorem check31133 : FifthStrict.CornerKernel.rawCheck f31133 t31133 c31133.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31133 : StrictCut c31133 := physical c31133 f31133 t31133 check31133
theorem check31199 : FifthStrict.CornerKernel.rawCheck f31199 t31199 c31199.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31199 : StrictCut c31199 := physical c31199 f31199 t31199 check31199
theorem check32250 : FifthStrict.CornerKernel.rawCheck f32250 t32250 c32250.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32250 : StrictCut c32250 := physical c32250 f32250 t32250 check32250
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29466
  · exact area29657
  · exact area30328
  · exact area30532
  · exact area30536
  · exact area31133
  · exact area31199
  · exact area32250
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1002
