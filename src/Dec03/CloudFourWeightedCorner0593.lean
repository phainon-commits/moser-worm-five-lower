import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0593
def c29517 : Cut := ⟨29517,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f29517 : AnnotatedLeaf := [⟨⟨17321398883547230,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨862593820985661,[2, 1, 3, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨21724302062877891,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨16899393511584506,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15249905758932646,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29517 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done))
def c29526 : Cut := ⟨29526,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,-221206725633273),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f29526 : AnnotatedLeaf := [⟨⟨16700660612584206,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19419578105794882,[2, 10, 1, 5, 0, 9, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24176658339349379,[4, 0, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨160240308687497,[4, 0, 9, 6, 2, 10, 1, 11, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11600456671511968,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t29526 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,1) .done .done)) .done)
def c29546 : Cut := ⟨29546,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f29546 : AnnotatedLeaf := [⟨⟨16717550751810848,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8017927391665712,[4, 12, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨22661604526256834,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4538489626173284,[2, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20122021742021255,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29546 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))
def c29609 : Cut := ⟨29609,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f29609 : AnnotatedLeaf := [⟨⟨14568300077936948,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9145007683101279,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨12999917687084306,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22561818039673424,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨12782550550131976,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t29609 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c29612 : Cut := ⟨29612,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29612 : AnnotatedLeaf := [⟨⟨16605029287898516,[5, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2984768579375140,[4, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25022353908917954,[0, 2, 7, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1669803308777454,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25775638952958870,[5, 0, 2, 7, 1]⟩,.terminal⟩]
def t29612 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c29664 : Cut := ⟨29664,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f29664 : AnnotatedLeaf := [⟨⟨9528016484409981,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10355555798243071,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15979228395114314,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24657272883745693,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11537520476414875,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29664 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) .done (.branch (1,0) .done .done)))
def c29673 : Cut := ⟨29673,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f29673 : AnnotatedLeaf := [⟨⟨19404162104110992,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨18663987073873973,[2, 7, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5591284875670300,[2, 7, 1, 4, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨20230245855370600,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8167914128902069,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29673 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (0,3) .done .done) .done))
def c29679 : Cut := ⟨29679,[(61310060517579817,62489100142917890),(334257733783343802,335142013502347357),(0,7074237752028440),(2039772595028458,2379734694199868),(-4843621399236970,-4305441243766195),(-4079545190056918,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f29679 : AnnotatedLeaf := [⟨⟨10912133266278045,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22692968746983346,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8814151123648265,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25552916279662226,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4085424621356051,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t29679 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def cuts : List Cut := [c29517,c29526,c29546,c29609,c29612,c29664,c29673,c29679]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29517,t29517,c29517.box),(f29526,t29526,c29526.box),(f29546,t29546,c29546.box),(f29609,t29609,c29609.box),(f29612,t29612,c29612.box),(f29664,t29664,c29664.box),(f29673,t29673,c29673.box),(f29679,t29679,c29679.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29517 : FifthStrict.CornerKernel.rawCheck f29517 t29517 c29517.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29517 : StrictCut c29517 := physical c29517 f29517 t29517 check29517
theorem check29526 : FifthStrict.CornerKernel.rawCheck f29526 t29526 c29526.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29526 : StrictCut c29526 := physical c29526 f29526 t29526 check29526
theorem check29546 : FifthStrict.CornerKernel.rawCheck f29546 t29546 c29546.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29546 : StrictCut c29546 := physical c29546 f29546 t29546 check29546
theorem check29609 : FifthStrict.CornerKernel.rawCheck f29609 t29609 c29609.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29609 : StrictCut c29609 := physical c29609 f29609 t29609 check29609
theorem check29612 : FifthStrict.CornerKernel.rawCheck f29612 t29612 c29612.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29612 : StrictCut c29612 := physical c29612 f29612 t29612 check29612
theorem check29664 : FifthStrict.CornerKernel.rawCheck f29664 t29664 c29664.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29664 : StrictCut c29664 := physical c29664 f29664 t29664 check29664
theorem check29673 : FifthStrict.CornerKernel.rawCheck f29673 t29673 c29673.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29673 : StrictCut c29673 := physical c29673 f29673 t29673 check29673
theorem check29679 : FifthStrict.CornerKernel.rawCheck f29679 t29679 c29679.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29679 : StrictCut c29679 := physical c29679 f29679 t29679 check29679
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29517
  · exact area29526
  · exact area29546
  · exact area29609
  · exact area29612
  · exact area29664
  · exact area29673
  · exact area29679
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0593
