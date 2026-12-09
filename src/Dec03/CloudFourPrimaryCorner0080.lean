import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0080
def c876 : Cut := ⟨876,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3094979016512442,3537118876014220),(-2719696793371279,-2039772595028460),(-2690900777353873,-2421810699618486),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f876 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t876 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (1,1) .done .done)))
def c879 : Cut := ⟨879,[(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(4421398595017775,5305678314021330),(-3399620991714099,-2719696793371279),(-2421810699618486,-2152720621883098),(-6799241983428197,-6119317785085377),(-3767261088295421,-3229080932824647),(-2039772595028460,-1359848396685640),(-672725194338469,-538180155470775)]⟩
def f879 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t879 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)
def c880 : Cut := ⟨880,[(60131020892241743,61310060517579817),(332268104415585803,332378639380461247),(4863538454519552,5084608384270441),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f880 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t880 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (2,0) .done .done) .done) .done)
def c886 : Cut := ⟨886,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-679924198342820,0),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,-403635116603082)]⟩
def f886 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t886 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)
def c888 : Cut := ⟨888,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-538180155470775,0)]⟩
def f888 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t888 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (0,1) .done .done)))
def c911 : Cut := ⟨911,[(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2202474228838465),(-679924198342820,-339962099171410),(-1076360310941549,0)]⟩
def f911 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t911 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)
def c921 : Cut := ⟨921,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-918928879487483),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f921 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩]
def t921 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c932 : Cut := ⟨932,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,-316741404384698),(-5439393586742557,-2719696793371279),(-538180155470775,0)]⟩
def f932 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t932 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (2,3) .done .done) .done) .done)
def cuts : List Cut := [c876,c879,c880,c886,c888,c911,c921,c932]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f876,t876,c876.box),(f879,t879,c879.box),(f880,t880,c880.box),(f886,t886,c886.box),(f888,t888,c888.box),(f911,t911,c911.box),(f921,t921,c921.box),(f932,t932,c932.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check876 : FifthStrict.CornerKernel.rawCheck f876 t876 c876.box = true := check_of_batch batchCheckOK 0 rfl
theorem area876 : StrictCut c876 := physical c876 f876 t876 check876
theorem check879 : FifthStrict.CornerKernel.rawCheck f879 t879 c879.box = true := check_of_batch batchCheckOK 1 rfl
theorem area879 : StrictCut c879 := physical c879 f879 t879 check879
theorem check880 : FifthStrict.CornerKernel.rawCheck f880 t880 c880.box = true := check_of_batch batchCheckOK 2 rfl
theorem area880 : StrictCut c880 := physical c880 f880 t880 check880
theorem check886 : FifthStrict.CornerKernel.rawCheck f886 t886 c886.box = true := check_of_batch batchCheckOK 3 rfl
theorem area886 : StrictCut c886 := physical c886 f886 t886 check886
theorem check888 : FifthStrict.CornerKernel.rawCheck f888 t888 c888.box = true := check_of_batch batchCheckOK 4 rfl
theorem area888 : StrictCut c888 := physical c888 f888 t888 check888
theorem check911 : FifthStrict.CornerKernel.rawCheck f911 t911 c911.box = true := check_of_batch batchCheckOK 5 rfl
theorem area911 : StrictCut c911 := physical c911 f911 t911 check911
theorem check921 : FifthStrict.CornerKernel.rawCheck f921 t921 c921.box = true := check_of_batch batchCheckOK 6 rfl
theorem area921 : StrictCut c921 := physical c921 f921 t921 check921
theorem check932 : FifthStrict.CornerKernel.rawCheck f932 t932 c932.box = true := check_of_batch batchCheckOK 7 rfl
theorem area932 : StrictCut c932 := physical c932 f932 t932 check932
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area876
  · exact area879
  · exact area880
  · exact area886
  · exact area888
  · exact area911
  · exact area921
  · exact area932
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0080
