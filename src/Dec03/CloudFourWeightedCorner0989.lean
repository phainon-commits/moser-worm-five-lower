import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0989
def c9842 : Cut := ⟨9842,[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-6727251943384680,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f9842 : AnnotatedLeaf := [⟨⟨2422948707624073,[6, 2, 7, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨9491670355238544,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35954534786733390,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24188440188331927,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t9842 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (0,3) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done)) .done) .done)
def c10598 : Cut := ⟨10598,[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-19037877553598949,-16318180760227671),(-11430555950039560,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f10598 : AnnotatedLeaf := [⟨⟨17991483203763089,[4, 9, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1961836454358760,[4, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27306507393459957,[4, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24797766986346128,[4, 9, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t10598 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) (.branch (1,1) .done (.branch (0,0) .done (.branch (1,3) .done (.branch (0,1) .done .done)))) .done)))
def c11042 : Cut := ⟨11042,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11042 : AnnotatedLeaf := [⟨⟨1110687971169777,[9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22034219137003112,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29170330401451307,[9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19742356528303738,[9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t11042 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (2,3) .done (.branch (2,1) (.branch (0,3) (.branch (0,1) (.branch (1,3) .done .done) .done) .done) .done)) .done))
def c11332 : Cut := ⟨11332,[(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,0),(-1614540466412324,-538180155470775)]⟩
def f11332 : AnnotatedLeaf := [⟨⟨8508940087231140,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25071042936979006,[0, 9, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23644118179644889,[2, 7, 10, 1, 3, 4, 5, 12, 0, 6]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14833492834072899,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11332 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,0) (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done) .done)) .done)
def c11727 : Cut := ⟨11727,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-5439393586742557,-1359848396685640),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f11727 : AnnotatedLeaf := [⟨⟨21334005397696478,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15450322268169003,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18231440666467835,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17041825705594618,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t11727 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (2,3) .done .done) (.branch (1,3) .done (.branch (2,3) (.branch (2,1) .done .done) .done))) .done))
def c11842 : Cut := ⟨11842,[(61310060517579817,62489100142917890),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f11842 : AnnotatedLeaf := [⟨⟨25379662009363749,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19456132255312398,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23077861503233177,[8, 10, 1, 4, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4143938270018610,[0, 9, 7, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11842 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)))))
def c11900 : Cut := ⟨11900,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f11900 : AnnotatedLeaf := [⟨⟨22611954754294474,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23823113494633151,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14675711562999780,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨10946814226000529,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t11900 : CornerProof.Search := (.branch (1,0) (.branch (2,1) (.branch (0,0) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (1,3) .done .done))))) .done) .done)
def c12934 : Cut := ⟨12934,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f12934 : AnnotatedLeaf := [⟨⟨6755521369260377,[0, 6, 2, 10, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1253501513231121,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨34546159021790547,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨29502412133645889,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12934 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (2,3) .done (.branch (2,1) (.branch (0,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done)) .done) .done)
def cuts : List Cut := [c9842,c10598,c11042,c11332,c11727,c11842,c11900,c12934]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9842,t9842,c9842.box),(f10598,t10598,c10598.box),(f11042,t11042,c11042.box),(f11332,t11332,c11332.box),(f11727,t11727,c11727.box),(f11842,t11842,c11842.box),(f11900,t11900,c11900.box),(f12934,t12934,c12934.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9842 : FifthStrict.CornerKernel.rawCheck f9842 t9842 c9842.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9842 : StrictCut c9842 := physical c9842 f9842 t9842 check9842
theorem check10598 : FifthStrict.CornerKernel.rawCheck f10598 t10598 c10598.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10598 : StrictCut c10598 := physical c10598 f10598 t10598 check10598
theorem check11042 : FifthStrict.CornerKernel.rawCheck f11042 t11042 c11042.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11042 : StrictCut c11042 := physical c11042 f11042 t11042 check11042
theorem check11332 : FifthStrict.CornerKernel.rawCheck f11332 t11332 c11332.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11332 : StrictCut c11332 := physical c11332 f11332 t11332 check11332
theorem check11727 : FifthStrict.CornerKernel.rawCheck f11727 t11727 c11727.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11727 : StrictCut c11727 := physical c11727 f11727 t11727 check11727
theorem check11842 : FifthStrict.CornerKernel.rawCheck f11842 t11842 c11842.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11842 : StrictCut c11842 := physical c11842 f11842 t11842 check11842
theorem check11900 : FifthStrict.CornerKernel.rawCheck f11900 t11900 c11900.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11900 : StrictCut c11900 := physical c11900 f11900 t11900 check11900
theorem check12934 : FifthStrict.CornerKernel.rawCheck f12934 t12934 c12934.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12934 : StrictCut c12934 := physical c12934 f12934 t12934 check12934
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9842
  · exact area10598
  · exact area11042
  · exact area11332
  · exact area11727
  · exact area11842
  · exact area11900
  · exact area12934
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0989
