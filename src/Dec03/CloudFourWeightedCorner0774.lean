import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0774
def c20753 : Cut := ⟨20753,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-4079545190056918,0),(-4843621399236970,-4305441243766195),(-5439393586742557,0),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f20753 : AnnotatedLeaf := [⟨⟨1164535099095533,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5324339442514979,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12290825624524527,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18164909529604646,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12980182396114092,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22132801946074155,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t20753 : CornerProof.Search := (.branch (1,3) (.branch (0,3) (.branch (1,1) (.branch (2,3) .done .done) .done) .done) .done)
theorem check20753 : FifthStrict.CornerKernel.rawCheck f20753 t20753 c20753.box = true := by decide +kernel
theorem area20753 : StrictCut c20753 := physical c20753 f20753 t20753 check20753
def c20776 : Cut := ⟨20776,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,10611356628042660),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f20776 : AnnotatedLeaf := [⟨⟨2754631972285528,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17347026221603014,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨840656317963784,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1161460761845905,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19091045033187051,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨30862773731042651,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t20776 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) (.branch (2,3) .done .done))
theorem check20776 : FifthStrict.CornerKernel.rawCheck f20776 t20776 c20776.box = true := by decide +kernel
theorem area20776 : StrictCut c20776 := physical c20776 f20776 t20776 check20776
def c20918 : Cut := ⟨20918,[(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f20918 : AnnotatedLeaf := [⟨⟨13568963830507533,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1610246408658168,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12921470576146459,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨407404629083785,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28624565968581023,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14924942624950966,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20918 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (1,0) .done .done))))
theorem check20918 : FifthStrict.CornerKernel.rawCheck f20918 t20918 c20918.box = true := by decide +kernel
theorem area20918 : StrictCut c20918 := physical c20918 f20918 t20918 check20918
def c20922 : Cut := ⟨20922,[(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f20922 : AnnotatedLeaf := [⟨⟨3543395365384552,[0, 9, 2, 7, 10, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3579515387317568,[2, 7, 3, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨24583427973145249,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11669301277888882,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1946961963547644,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26734992070644037,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20922 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done)
theorem check20922 : FifthStrict.CornerKernel.rawCheck f20922 t20922 c20922.box = true := by decide +kernel
theorem area20922 : StrictCut c20922 := physical c20922 f20922 t20922 check20922
def c20956 : Cut := ⟨20956,[(56593902016227524,61310060517579817),(0,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f20956 : AnnotatedLeaf := [⟨⟨326789115297347,[2, 6, 10, 1, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨195227513024403,[0, 9, 2, 1, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18334045996634,[0, 2, 1, 8]⟩,.terminal⟩,⟨⟨18802732079032571,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7503120485915427,[0, 9, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45211390798661551,[2, 10, 1, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t20956 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))
theorem check20956 : FifthStrict.CornerKernel.rawCheck f20956 t20956 c20956.box = true := by decide +kernel
theorem area20956 : StrictCut c20956 := physical c20956 f20956 t20956 check20956
def c21080 : Cut := ⟨21080,[(61310060517579817,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8599181054836570,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f21080 : AnnotatedLeaf := [⟨⟨11827452480822340,[0, 8, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17782353078943954,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5368909220786349,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12213747621581041,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17014244563598446,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7850887072195803,[0, 5, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t21080 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (1,0) (.branch (0,3) .done .done) .done)) .done)
theorem check21080 : FifthStrict.CornerKernel.rawCheck f21080 t21080 c21080.box = true := by decide +kernel
theorem area21080 : StrictCut c21080 := physical c21080 f21080 t21080 check21080
def c21315 : Cut := ⟨21315,[(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f21315 : AnnotatedLeaf := [⟨⟨349845239196629,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5410423978570688,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨23737470354250623,[0, 9, 8, 3, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19009939796574187,[0, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12338786930604603,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11211127738731202,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t21315 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done)
theorem check21315 : FifthStrict.CornerKernel.rawCheck f21315 t21315 c21315.box = true := by decide +kernel
theorem area21315 : StrictCut c21315 := physical c21315 f21315 t21315 check21315
def c21509 : Cut := ⟨21509,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-5439393586742557,-4759469388399738),(-4305441243766195,-2690900777353873),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f21509 : AnnotatedLeaf := [⟨⟨3436025515042774,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3785660490529846,[2, 7, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15617776118320209,[2, 7, 10, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23903016359221958,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21587434550001256,[2, 7, 10, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3727681004811890,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21509 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done)
theorem check21509 : FifthStrict.CornerKernel.rawCheck f21509 t21509 c21509.box = true := by decide +kernel
theorem area21509 : StrictCut c21509 := physical c21509 f21509 t21509 check21509
def cuts : List Cut := [c20753,c20776,c20918,c20922,c20956,c21080,c21315,c21509]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20753
  · exact area20776
  · exact area20918
  · exact area20922
  · exact area20956
  · exact area21080
  · exact area21315
  · exact area21509
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0774
