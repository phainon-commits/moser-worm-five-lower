import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0719
def c29267 : Cut := ⟨29267,[(56593902016227524,58951981266903670),(205152894808824767,219301370312881648),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]⟩
def f29267 : AnnotatedLeaf := [⟨⟨23685902265071354,[0, 7, 8, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨17459202944526266,[0, 9, 2, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3713963324863332,[0, 9, 7, 8, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27198525503466981,[0, 2, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t29267 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (2,3) (.branch (0,0) .done .done) .done) .done))
def c29302 : Cut := ⟨29302,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29302 : AnnotatedLeaf := [⟨⟨35370094808227331,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨6633593723073188,[4, 0, 8, 3, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨2593925741949147,[0, 8, 3, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨27459979764678268,[0, 8, 5, 3, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t29302 : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,0) .done .done) .done)))
def c29316 : Cut := ⟨29316,[(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)]⟩
def f29316 : AnnotatedLeaf := [⟨⟨36972126113002168,[2, 1, 6, 0]⟩,.terminal⟩,⟨⟨18803951725869257,[8, 1, 3, 4, 0, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11425391077871703,[0, 7, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4856125121184805,[8, 1, 4, 0, 7]⟩,.terminal⟩]
def t29316 : CornerProof.Search := (.branch (1,0) .done (.branch (0,2) (.branch (0,0) (.branch (1,3) .done .done) .done) .done))
def c29430 : Cut := ⟨29430,[(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(12238635570170752,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f29430 : AnnotatedLeaf := [⟨⟨16472102538034420,[0, 2, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22408329554794967,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨28942657876075089,[0, 2, 1, 3, 5, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4234504069023457,[0, 9, 7, 2, 1, 3, 5, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t29430 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)
def c29520 : Cut := ⟨29520,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f29520 : AnnotatedLeaf := [⟨⟨13719206319265386,[9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21798653826669150,[2, 7, 1, 3, 5, 12, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨14705691283820139,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21834042608173258,[9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t29520 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (0,1) (.branch (2,1) .done .done) .done) .done))
def c29602 : Cut := ⟨29602,[(63668139768255964,66026219018932111),(334257733783343802,339563412097365133),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f29602 : AnnotatedLeaf := [⟨⟨10414632504945442,[2, 1, 11, 8, 5, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19652236925429025,[0, 9, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14479927477119028,[0, 6, 2, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨27510797130434438,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29602 : CornerProof.Search := (.branch (0,1) (.branch (2,3) (.branch (0,3) (.branch (2,1) .done .done) .done) .done) .done)
def c29605 : Cut := ⟨29605,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f29605 : AnnotatedLeaf := [⟨⟨23794934556056150,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20654061128674056,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7314388525333590,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20294209827864138,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t29605 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (0,0) (.branch (1,1) .done .done) .done) .done))
def c29611 : Cut := ⟨29611,[(0,4716158501352293),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]⟩
def f29611 : AnnotatedLeaf := [⟨⟨24797236473541054,[9, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15524759564250033,[2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28037033595578238,[4, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3698564404558609,[2, 7, 10, 1, 8, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t29611 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,0) .done (.branch (1,0) .done .done)) .done))
def cuts : List Cut := [c29267,c29302,c29316,c29430,c29520,c29602,c29605,c29611]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29267,t29267,c29267.box),(f29302,t29302,c29302.box),(f29316,t29316,c29316.box),(f29430,t29430,c29430.box),(f29520,t29520,c29520.box),(f29602,t29602,c29602.box),(f29605,t29605,c29605.box),(f29611,t29611,c29611.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29267 : FifthStrict.CornerKernel.rawCheck f29267 t29267 c29267.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29267 : StrictCut c29267 := physical c29267 f29267 t29267 check29267
theorem check29302 : FifthStrict.CornerKernel.rawCheck f29302 t29302 c29302.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29302 : StrictCut c29302 := physical c29302 f29302 t29302 check29302
theorem check29316 : FifthStrict.CornerKernel.rawCheck f29316 t29316 c29316.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29316 : StrictCut c29316 := physical c29316 f29316 t29316 check29316
theorem check29430 : FifthStrict.CornerKernel.rawCheck f29430 t29430 c29430.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29430 : StrictCut c29430 := physical c29430 f29430 t29430 check29430
theorem check29520 : FifthStrict.CornerKernel.rawCheck f29520 t29520 c29520.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29520 : StrictCut c29520 := physical c29520 f29520 t29520 check29520
theorem check29602 : FifthStrict.CornerKernel.rawCheck f29602 t29602 c29602.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29602 : StrictCut c29602 := physical c29602 f29602 t29602 check29602
theorem check29605 : FifthStrict.CornerKernel.rawCheck f29605 t29605 c29605.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29605 : StrictCut c29605 := physical c29605 f29605 t29605 check29605
theorem check29611 : FifthStrict.CornerKernel.rawCheck f29611 t29611 c29611.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29611 : StrictCut c29611 := physical c29611 f29611 t29611 check29611
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29267
  · exact area29302
  · exact area29316
  · exact area29430
  · exact area29520
  · exact area29602
  · exact area29605
  · exact area29611
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0719
