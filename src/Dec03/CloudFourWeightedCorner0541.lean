import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0541
def c21094 : Cut := ⟨21094,[(66026219018932111,70742377520284405),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]⟩
def f21094 : AnnotatedLeaf := [⟨⟨22586555555846571,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7663012043350553,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16887151142518001,[0, 8, 5, 10, 1, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨24920875296212809,[0, 9, 5, 1, 11, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t21094 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done)
def c21209 : Cut := ⟨21209,[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f21209 : AnnotatedLeaf := [⟨⟨22845827210192809,[4, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14239433685989808,[4, 8, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18362884833225382,[4, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16609448308519934,[4, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t21209 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (2,3) .done .done) .done))
def c21343 : Cut := ⟨21343,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(1174495548261802,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21343 : AnnotatedLeaf := [⟨⟨26529562931686120,[0, 9, 2, 3, 1, 4, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨25291890743736376,[0, 9, 8, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨4788886883151322,[0, 9, 8, 3, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨15447253479354116,[0, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t21343 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c21460 : Cut := ⟨21460,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(0,7074237752028440),(-10878787173485114,-2719696793371279),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f21460 : AnnotatedLeaf := [⟨⟨14174689145048451,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨2463853570014895,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10630041198962089,[0, 9, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨44789010123902499,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t21460 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def c21531 : Cut := ⟨21531,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-5439393586742557,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]⟩
def f21531 : AnnotatedLeaf := [⟨⟨23291298330558935,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20337405421422730,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7171549052216970,[2, 10, 1, 5, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨21257341233729299,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t21531 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done (.branch (1,0) .done .done)))
def c21580 : Cut := ⟨21580,[(0,4716158501352293),(314803579965265592,318340698841279812),(0,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f21580 : AnnotatedLeaf := [⟨⟨17437194122808089,[5, 12, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5500795664062125,[9, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33618700001832289,[5, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15500904249225431,[9, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t21580 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)
def c21581 : Cut := ⟨21581,[(0,9432317002704587),(311266461089251372,314803579965265592),(0,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,16849541384998695),(-5439393586742557,0),(0,8610882487532388)]⟩
def f21581 : AnnotatedLeaf := [⟨⟨4086045105212266,[4, 0, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28970299457350773,[4, 0, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15771986487491198,[0, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23229262987873697,[5, 9, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t21581 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)
def c21643 : Cut := ⟨21643,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21643 : AnnotatedLeaf := [⟨⟨16394884211978483,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18340634312855348,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10825735501276364,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26496340011817739,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21643 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done))
def cuts : List Cut := [c21094,c21209,c21343,c21460,c21531,c21580,c21581,c21643]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21094,t21094,c21094.box),(f21209,t21209,c21209.box),(f21343,t21343,c21343.box),(f21460,t21460,c21460.box),(f21531,t21531,c21531.box),(f21580,t21580,c21580.box),(f21581,t21581,c21581.box),(f21643,t21643,c21643.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21094 : FifthStrict.CornerKernel.rawCheck f21094 t21094 c21094.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21094 : StrictCut c21094 := physical c21094 f21094 t21094 check21094
theorem check21209 : FifthStrict.CornerKernel.rawCheck f21209 t21209 c21209.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21209 : StrictCut c21209 := physical c21209 f21209 t21209 check21209
theorem check21343 : FifthStrict.CornerKernel.rawCheck f21343 t21343 c21343.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21343 : StrictCut c21343 := physical c21343 f21343 t21343 check21343
theorem check21460 : FifthStrict.CornerKernel.rawCheck f21460 t21460 c21460.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21460 : StrictCut c21460 := physical c21460 f21460 t21460 check21460
theorem check21531 : FifthStrict.CornerKernel.rawCheck f21531 t21531 c21531.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21531 : StrictCut c21531 := physical c21531 f21531 t21531 check21531
theorem check21580 : FifthStrict.CornerKernel.rawCheck f21580 t21580 c21580.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21580 : StrictCut c21580 := physical c21580 f21580 t21580 check21580
theorem check21581 : FifthStrict.CornerKernel.rawCheck f21581 t21581 c21581.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21581 : StrictCut c21581 := physical c21581 f21581 t21581 check21581
theorem check21643 : FifthStrict.CornerKernel.rawCheck f21643 t21643 c21643.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21643 : StrictCut c21643 := physical c21643 f21643 t21643 check21643
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21094
  · exact area21209
  · exact area21343
  · exact area21460
  · exact area21531
  · exact area21580
  · exact area21581
  · exact area21643
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0541
