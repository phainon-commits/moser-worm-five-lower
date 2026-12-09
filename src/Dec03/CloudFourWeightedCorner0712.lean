import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0712
def c21300 : Cut := ⟨21300,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-1359848396685640,0),(8610882487532388,12916323731298582),(0,1359848396685639),(10763603109415485,12916323731298582),(0,5439393586742556),(0,8610882487532388)]⟩
def f21300 : AnnotatedLeaf := [⟨⟨9428783305529371,[0, 2, 1, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨11823083280435303,[0, 8, 1, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨1382969841143762,[0, 8, 5, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨49422757610819499,[0, 2, 8, 5, 1, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def t21300 : CornerProof.Search := (.branch (0,3) (.branch (1,3) (.branch (0,0) .done .done) (.branch (0,1) .done .done)) .done)
def c21307 : Cut := ⟨21307,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,8159090380113834),(4305441243766194,12916323731298582),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f21307 : AnnotatedLeaf := [⟨⟨55950186784292787,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3437445121702915,[0, 9, 8, 5, 1, 4, 7]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1898747506800926,[0, 9, 8, 5, 1, 6, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10771214625131305,[0, 9, 8, 3, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t21307 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (2,1) .done (.branch (1,1) .done .done)) .done) .done)
def c21355 : Cut := ⟨21355,[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(0,4079545190056917),(-2152720621883098,0)]⟩
def f21355 : AnnotatedLeaf := [⟨⟨6954822939838569,[0, 7, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32933118976112717,[2, 10, 1, 3, 6, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21582117996597950,[0, 7, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10587534125378698,[0, 9, 7, 8, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t21355 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done)
def c21466 : Cut := ⟨21466,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f21466 : AnnotatedLeaf := [⟨⟨32765694780924560,[9, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨11006387758807404,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15151743397555385,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨13133768100640585,[2, 7, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t21466 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done (.branch (2,0) .done (.branch (0,0) .done .done))) .done)
def c21557 : Cut := ⟨21557,[(16506554754733027,18864634005409174),(318340698841279812,339563412097365133),(10611356628042660,14148475504056880),(-21757574346970227,-13598483966856393),(0,4305441243766194),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f21557 : AnnotatedLeaf := [⟨⟨17442794150786340,[5, 9, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9092409737591445,[4, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨36348987676260074,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9173402473290076,[5, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t21557 : CornerProof.Search := (.branch (1,0) (.branch (0,0) (.branch (2,0) .done .done) (.branch (2,0) .done .done)) .done)
def c21571 : Cut := ⟨21571,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-6458161865649292,-2152720621883098),(-1359848396685640,0),(0,2152720621883097)]⟩
def f21571 : AnnotatedLeaf := [⟨⟨30047174648772022,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7137918115754806,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12105690642236265,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22766810631164841,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t21571 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (0,3) .done (.branch (2,1) .done .done)) .done) .done)
def c21634 : Cut := ⟨21634,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21634 : AnnotatedLeaf := [⟨⟨706468215681689,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨154877638108889,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨70775718336370282,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨420529847767074,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t21634 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) .done (.branch (1,0) .done .done))))
def c25803 : Cut := ⟨25803,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f25803 : AnnotatedLeaf := [⟨⟨1803874388820363,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨1530398309451076,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨22620495308570225,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨46102826031086270,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25803 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done .done)) .done))
def cuts : List Cut := [c21300,c21307,c21355,c21466,c21557,c21571,c21634,c25803]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21300,t21300,c21300.box),(f21307,t21307,c21307.box),(f21355,t21355,c21355.box),(f21466,t21466,c21466.box),(f21557,t21557,c21557.box),(f21571,t21571,c21571.box),(f21634,t21634,c21634.box),(f25803,t25803,c25803.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21300 : FifthStrict.CornerKernel.rawCheck f21300 t21300 c21300.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21300 : StrictCut c21300 := physical c21300 f21300 t21300 check21300
theorem check21307 : FifthStrict.CornerKernel.rawCheck f21307 t21307 c21307.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21307 : StrictCut c21307 := physical c21307 f21307 t21307 check21307
theorem check21355 : FifthStrict.CornerKernel.rawCheck f21355 t21355 c21355.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21355 : StrictCut c21355 := physical c21355 f21355 t21355 check21355
theorem check21466 : FifthStrict.CornerKernel.rawCheck f21466 t21466 c21466.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21466 : StrictCut c21466 := physical c21466 f21466 t21466 check21466
theorem check21557 : FifthStrict.CornerKernel.rawCheck f21557 t21557 c21557.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21557 : StrictCut c21557 := physical c21557 f21557 t21557 check21557
theorem check21571 : FifthStrict.CornerKernel.rawCheck f21571 t21571 c21571.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21571 : StrictCut c21571 := physical c21571 f21571 t21571 check21571
theorem check21634 : FifthStrict.CornerKernel.rawCheck f21634 t21634 c21634.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21634 : StrictCut c21634 := physical c21634 f21634 t21634 check21634
theorem check25803 : FifthStrict.CornerKernel.rawCheck f25803 t25803 c25803.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25803 : StrictCut c25803 := physical c25803 f25803 t25803 check25803
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21300
  · exact area21307
  · exact area21355
  · exact area21466
  · exact area21557
  · exact area21571
  · exact area21634
  · exact area25803
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0712
