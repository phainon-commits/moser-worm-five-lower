import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0179
def c30709 : Cut := ⟨30709,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30709 : AnnotatedLeaf := [⟨⟨36895422101185487,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3365913692216652,[0, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨673165574324430,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7390583889908347,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23732508780293018,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t30709 : CornerProof.Search := (.branch (1,0) .done .done)
def c30725 : Cut := ⟨30725,[(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(3229080932824645,4305441243766194),(-13598483966856393,-10878787173485114),(2152720621883097,6458161865649291),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f30725 : AnnotatedLeaf := [⟨⟨36895422101185487,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3365913692216652,[0, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨673165574324430,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7390583889908347,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23732508780293018,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t30725 : CornerProof.Search := (.branch (2,0) .done .done)
def c30726 : Cut := ⟨30726,[(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f30726 : AnnotatedLeaf := [⟨⟨16476309348904051,[4, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6427979677695376,[4, 7, 9, 1, 11, 6]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15587064667338086,[4, 0, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22209571746474193,[4, 7, 0, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11356668597516226,[9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t30726 : CornerProof.Search := (.branch (0,3) .done .done)
def c30796 : Cut := ⟨30796,[(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f30796 : AnnotatedLeaf := [⟨⟨22200401431026952,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2899492527013605,[0, 9, 7, 8, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32917632679150095,[0, 9, 2, 1, 11, 3, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1107360281637559,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12932707119099723,[0, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t30796 : CornerProof.Search := (.branch (2,0) .done .done)
def c31077 : Cut := ⟨31077,[(61310060517579817,62489100142917890),(334257733783343802,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f31077 : AnnotatedLeaf := [⟨⟨5290871284157747,[5, 0, 9, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10806310708653042,[5, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12048299218543252,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29124904458648999,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14787208367924893,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31077 : CornerProof.Search := (.branch (2,3) .done .done)
def c31095 : Cut := ⟨31095,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-6458161865649292,-2437750199707644),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f31095 : AnnotatedLeaf := [⟨⟨6866202403407865,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨7694464599024344,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17681019511037086,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11066994763640747,[2, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28748912760817892,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t31095 : CornerProof.Search := (.branch (1,1) .done .done)
def c31123 : Cut := ⟨31123,[(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]⟩
def f31123 : AnnotatedLeaf := [⟨⟨10814517780383586,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11483944358210983,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22549127233649646,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨438290315735696,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26771714349948022,[5, 9, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t31123 : CornerProof.Search := (.branch (0,3) .done .done)
def c31157 : Cut := ⟨31157,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f31157 : AnnotatedLeaf := [⟨⟨4172635355132038,[0, 2, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6934312977609085,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31815841728961296,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14789335378775040,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14345468597450475,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31157 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c30709,c30725,c30726,c30796,c31077,c31095,c31123,c31157]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30709,t30709,c30709.box),(f30725,t30725,c30725.box),(f30726,t30726,c30726.box),(f30796,t30796,c30796.box),(f31077,t31077,c31077.box),(f31095,t31095,c31095.box),(f31123,t31123,c31123.box),(f31157,t31157,c31157.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30709 : FifthStrict.CornerKernel.rawCheck f30709 t30709 c30709.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30709 : StrictCut c30709 := physical c30709 f30709 t30709 check30709
theorem check30725 : FifthStrict.CornerKernel.rawCheck f30725 t30725 c30725.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30725 : StrictCut c30725 := physical c30725 f30725 t30725 check30725
theorem check30726 : FifthStrict.CornerKernel.rawCheck f30726 t30726 c30726.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30726 : StrictCut c30726 := physical c30726 f30726 t30726 check30726
theorem check30796 : FifthStrict.CornerKernel.rawCheck f30796 t30796 c30796.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30796 : StrictCut c30796 := physical c30796 f30796 t30796 check30796
theorem check31077 : FifthStrict.CornerKernel.rawCheck f31077 t31077 c31077.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31077 : StrictCut c31077 := physical c31077 f31077 t31077 check31077
theorem check31095 : FifthStrict.CornerKernel.rawCheck f31095 t31095 c31095.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31095 : StrictCut c31095 := physical c31095 f31095 t31095 check31095
theorem check31123 : FifthStrict.CornerKernel.rawCheck f31123 t31123 c31123.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31123 : StrictCut c31123 := physical c31123 f31123 t31123 check31123
theorem check31157 : FifthStrict.CornerKernel.rawCheck f31157 t31157 c31157.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31157 : StrictCut c31157 := physical c31157 f31157 t31157 check31157
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30709
  · exact area30725
  · exact area30726
  · exact area30796
  · exact area31077
  · exact area31095
  · exact area31123
  · exact area31157
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0179
