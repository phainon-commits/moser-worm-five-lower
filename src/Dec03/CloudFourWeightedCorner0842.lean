import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0842
def c20055 : Cut := ⟨20055,[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,6458161865649291)]⟩
def f20055 : AnnotatedLeaf := [⟨⟨24763510853400324,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13595992863772906,[0, 2, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨4620919622642596,[9, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨29077170698112108,[0, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t20055 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (2,0) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done))
def c20103 : Cut := ⟨20103,[(0,4716158501352293),(120262041784483484,123799160660497704),(0,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f20103 : AnnotatedLeaf := [⟨⟨24811322796426746,[2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19464757261088362,[0, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23043961719887658,[0, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4737552260525168,[9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t20103 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,0) (.branch (2,3) (.branch (0,0) .done .done) .done) .done) .done) .done)
def c20225 : Cut := ⟨20225,[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f20225 : AnnotatedLeaf := [⟨⟨12874816094299722,[9, 2, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2186222717180898,[9, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨51083481251376723,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5913073975070591,[4, 0, 9, 8, 5, 1, 6]⟩,(.rotate 1 .terminal)⟩]
def t20225 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done))
def c20385 : Cut := ⟨20385,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-6799241983428197,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f20385 : AnnotatedLeaf := [⟨⟨32626622864563519,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5864061342267788,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨33231369681291343,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨335540149805283,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20385 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done))
def c20412 : Cut := ⟨20412,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f20412 : AnnotatedLeaf := [⟨⟨27373296946233155,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13365302264535028,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13312880509040046,[2, 7, 1, 4, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18006114318119705,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t20412 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (1,0) (.branch (2,3) .done .done) .done)) .done))
def c20567 : Cut := ⟨20567,[(61310060517579817,63668139768255964),(318340698841279812,339563412097365133),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f20567 : AnnotatedLeaf := [⟨⟨25119501067389259,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨7693127778846625,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18635077601904486,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨20609887589787565,[2, 7, 10, 1, 3, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t20567 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,3) .done (.branch (1,2) (.branch (0,3) .done .done) .done)) .done) .done)
def c20570 : Cut := ⟨20570,[(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12292359730701596,-8610882487532389),(4759469388399736,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f20570 : AnnotatedLeaf := [⟨⟨41361434902238731,[0, 6, 7, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨15139989450025255,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨10153924815066893,[0, 9, 6, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨5402244870597055,[0, 9, 2, 10, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩]
def t20570 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done .done)) .done) .done))
def c20686 : Cut := ⟨20686,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-8159090380113836,0),(-12916323731298583,-4401273520380996),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]⟩
def f20686 : AnnotatedLeaf := [⟨⟨19667243476180933,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6266576425391364,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26299485097293758,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19824289039061879,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t20686 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)))
def cuts : List Cut := [c20055,c20103,c20225,c20385,c20412,c20567,c20570,c20686]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20055,t20055,c20055.box),(f20103,t20103,c20103.box),(f20225,t20225,c20225.box),(f20385,t20385,c20385.box),(f20412,t20412,c20412.box),(f20567,t20567,c20567.box),(f20570,t20570,c20570.box),(f20686,t20686,c20686.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20055 : FifthStrict.CornerKernel.rawCheck f20055 t20055 c20055.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20055 : StrictCut c20055 := physical c20055 f20055 t20055 check20055
theorem check20103 : FifthStrict.CornerKernel.rawCheck f20103 t20103 c20103.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20103 : StrictCut c20103 := physical c20103 f20103 t20103 check20103
theorem check20225 : FifthStrict.CornerKernel.rawCheck f20225 t20225 c20225.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20225 : StrictCut c20225 := physical c20225 f20225 t20225 check20225
theorem check20385 : FifthStrict.CornerKernel.rawCheck f20385 t20385 c20385.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20385 : StrictCut c20385 := physical c20385 f20385 t20385 check20385
theorem check20412 : FifthStrict.CornerKernel.rawCheck f20412 t20412 c20412.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20412 : StrictCut c20412 := physical c20412 f20412 t20412 check20412
theorem check20567 : FifthStrict.CornerKernel.rawCheck f20567 t20567 c20567.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20567 : StrictCut c20567 := physical c20567 f20567 t20567 check20567
theorem check20570 : FifthStrict.CornerKernel.rawCheck f20570 t20570 c20570.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20570 : StrictCut c20570 := physical c20570 f20570 t20570 check20570
theorem check20686 : FifthStrict.CornerKernel.rawCheck f20686 t20686 c20686.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20686 : StrictCut c20686 := physical c20686 f20686 t20686 check20686
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20055
  · exact area20103
  · exact area20225
  · exact area20385
  · exact area20412
  · exact area20567
  · exact area20570
  · exact area20686
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0842
