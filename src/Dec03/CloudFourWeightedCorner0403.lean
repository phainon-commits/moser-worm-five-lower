import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0403
def c31231 : Cut := ⟨31231,[(56593902016227524,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(0,5439393586742556),(-5381801554707744,-4843621399236970),(-5439393586742557,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31231 : AnnotatedLeaf := [⟨⟨22333390089416026,[0, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20390089302107155,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13632857299077070,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13750499751964848,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨1950757595362835,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t31231 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done .done) .done)
def c31303 : Cut := ⟨31303,[(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-2152720621883098,0)]⟩
def f31303 : AnnotatedLeaf := [⟨⟨9174999404514145,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16366064816539659,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10896632369867161,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨26405549480098287,[2, 10, 11, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨9214347966908681,[2, 10, 1, 4, 5, 12, 0, 9, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩]
def t31303 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) .done .done))
def c31373 : Cut := ⟨31373,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31373 : AnnotatedLeaf := [⟨⟨16876391341573919,[0, 9, 2, 7, 1, 4, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17998007784738958,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13833627928213292,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5032575578124429,[0, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18316991405277335,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31373 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c31386 : Cut := ⟨31386,[(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9178976677628063,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f31386 : AnnotatedLeaf := [⟨⟨19226116777038364,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30413983182703747,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1961291769043591,[0, 9, 7, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11068535066770902,[0, 6, 7, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9387667242371329,[0, 9, 6, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t31386 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done .done) .done)
def c31457 : Cut := ⟨31457,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31457 : AnnotatedLeaf := [⟨⟨22715502525733293,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2785777065868572,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨21996523165465112,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1312704103296775,[0, 9, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23247087177564182,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31457 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done .done) .done)
def c31552 : Cut := ⟨31552,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f31552 : AnnotatedLeaf := [⟨⟨19661697242496774,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15870703909756375,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17236413004132407,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3735546671397429,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15553233210144948,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31552 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c31736 : Cut := ⟨31736,[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f31736 : AnnotatedLeaf := [⟨⟨6096680699856658,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2556568923434707,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35941284476040475,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12161065546321191,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15301994392274902,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t31736 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done .done))
def c31749 : Cut := ⟨31749,[(61310060517579817,66026219018932111),(346637649849393573,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-16251605307944148,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]⟩
def f31749 : AnnotatedLeaf := [⟨⟨18536244793651428,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5667099763242863,[0, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3045090081014516,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37492014952629573,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7317144447389553,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal)))⟩]
def t31749 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) .done .done))
def cuts : List Cut := [c31231,c31303,c31373,c31386,c31457,c31552,c31736,c31749]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31231,t31231,c31231.box),(f31303,t31303,c31303.box),(f31373,t31373,c31373.box),(f31386,t31386,c31386.box),(f31457,t31457,c31457.box),(f31552,t31552,c31552.box),(f31736,t31736,c31736.box),(f31749,t31749,c31749.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31231 : FifthStrict.CornerKernel.rawCheck f31231 t31231 c31231.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31231 : StrictCut c31231 := physical c31231 f31231 t31231 check31231
theorem check31303 : FifthStrict.CornerKernel.rawCheck f31303 t31303 c31303.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31303 : StrictCut c31303 := physical c31303 f31303 t31303 check31303
theorem check31373 : FifthStrict.CornerKernel.rawCheck f31373 t31373 c31373.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31373 : StrictCut c31373 := physical c31373 f31373 t31373 check31373
theorem check31386 : FifthStrict.CornerKernel.rawCheck f31386 t31386 c31386.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31386 : StrictCut c31386 := physical c31386 f31386 t31386 check31386
theorem check31457 : FifthStrict.CornerKernel.rawCheck f31457 t31457 c31457.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31457 : StrictCut c31457 := physical c31457 f31457 t31457 check31457
theorem check31552 : FifthStrict.CornerKernel.rawCheck f31552 t31552 c31552.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31552 : StrictCut c31552 := physical c31552 f31552 t31552 check31552
theorem check31736 : FifthStrict.CornerKernel.rawCheck f31736 t31736 c31736.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31736 : StrictCut c31736 := physical c31736 f31736 t31736 check31736
theorem check31749 : FifthStrict.CornerKernel.rawCheck f31749 t31749 c31749.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31749 : StrictCut c31749 := physical c31749 f31749 t31749 check31749
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31231
  · exact area31303
  · exact area31373
  · exact area31386
  · exact area31457
  · exact area31552
  · exact area31736
  · exact area31749
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0403
