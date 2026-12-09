import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0872
def c21487 : Cut := ⟨21487,[(58951981266903670,60131020892241743),(325414936593308252,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f21487 : AnnotatedLeaf := [⟨⟨6485920907316819,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨6713068061229726,[2, 10, 1, 11, 8, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨20111175004559495,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20772155135989934,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17975274928831959,[2, 7, 10, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21487 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,2) (.branch (1,3) .done .done) .done)) .done))
def c21491 : Cut := ⟨21491,[(58951981266903670,60131020892241743),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-1359848396685640),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f21491 : AnnotatedLeaf := [⟨⟨7877034691252827,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12510107115360296,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13224664229024775,[2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27092350034944906,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11353437967345130,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21491 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done))))
def c21497 : Cut := ⟨21497,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f21497 : AnnotatedLeaf := [⟨⟨14180311712878947,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24946637878773126,[0, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨6808899250267549,[2, 7, 1, 3, 4, 12, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨16276752759745037,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9844992436263273,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t21497 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,1) (.branch (0,3) .done (.branch (1,1) .done .done)) .done) .done))
def c21566 : Cut := ⟨21566,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]⟩
def f21566 : AnnotatedLeaf := [⟨⟨5702367121963261,[0, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23438881987484924,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20465760944698384,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7404536898840532,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨15046047084940833,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t21566 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (1,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)) .done)
def c21610 : Cut := ⟨21610,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f21610 : AnnotatedLeaf := [⟨⟨15521744890688269,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5587318171584821,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9170557495362270,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18590790014437537,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23187183465855037,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21610 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) (.branch (2,1) .done (.branch (0,0) .done (.branch (2,0) .done .done))) .done))
def c21729 : Cut := ⟨21729,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f21729 : AnnotatedLeaf := [⟨⟨25059497772145157,[0, 9, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17356019856674056,[0, 9, 6, 2, 10, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨7882087289807085,[0, 9, 6, 2, 7, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15673660946163416,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6086328173138220,[2, 7, 10, 3, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t21729 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (0,0) (.branch (2,0) .done (.branch (0,1) .done .done)) .done)))
def c21851 : Cut := ⟨21851,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-13070345397402773,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-506911483113955)]⟩
def f21851 : AnnotatedLeaf := [⟨⟨6383925544581958,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28249870139337936,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7053340521806129,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10517636035894129,[6, 2, 7, 10, 1, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19852821796307782,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t21851 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) (.branch (2,0) .done .done) (.branch (2,0) (.branch (1,3) .done .done) .done)))
def c24264 : Cut := ⟨24264,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f24264 : AnnotatedLeaf := [⟨⟨8791962644888948,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨703708698766881,[9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4809529726518526,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨41534408436150836,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16217984531602742,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩]
def t24264 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) (.branch (1,1) .done .done) .done))) .done)
def cuts : List Cut := [c21487,c21491,c21497,c21566,c21610,c21729,c21851,c24264]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21487,t21487,c21487.box),(f21491,t21491,c21491.box),(f21497,t21497,c21497.box),(f21566,t21566,c21566.box),(f21610,t21610,c21610.box),(f21729,t21729,c21729.box),(f21851,t21851,c21851.box),(f24264,t24264,c24264.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21487 : FifthStrict.CornerKernel.rawCheck f21487 t21487 c21487.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21487 : StrictCut c21487 := physical c21487 f21487 t21487 check21487
theorem check21491 : FifthStrict.CornerKernel.rawCheck f21491 t21491 c21491.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21491 : StrictCut c21491 := physical c21491 f21491 t21491 check21491
theorem check21497 : FifthStrict.CornerKernel.rawCheck f21497 t21497 c21497.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21497 : StrictCut c21497 := physical c21497 f21497 t21497 check21497
theorem check21566 : FifthStrict.CornerKernel.rawCheck f21566 t21566 c21566.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21566 : StrictCut c21566 := physical c21566 f21566 t21566 check21566
theorem check21610 : FifthStrict.CornerKernel.rawCheck f21610 t21610 c21610.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21610 : StrictCut c21610 := physical c21610 f21610 t21610 check21610
theorem check21729 : FifthStrict.CornerKernel.rawCheck f21729 t21729 c21729.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21729 : StrictCut c21729 := physical c21729 f21729 t21729 check21729
theorem check21851 : FifthStrict.CornerKernel.rawCheck f21851 t21851 c21851.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21851 : StrictCut c21851 := physical c21851 f21851 t21851 check21851
theorem check24264 : FifthStrict.CornerKernel.rawCheck f24264 t24264 c24264.box = true := check_of_batch batchCheckOK 7 rfl
theorem area24264 : StrictCut c24264 := physical c24264 f24264 t24264 check24264
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21487
  · exact area21491
  · exact area21497
  · exact area21566
  · exact area21610
  · exact area21729
  · exact area21851
  · exact area24264
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0872
