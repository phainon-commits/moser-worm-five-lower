import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0182
def c26734 : Cut := ⟨26734,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-3742012107344530,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]⟩
def f26734 : AnnotatedLeaf := [⟨⟨29225177268778752,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨42832416769149184,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩]
def t26734 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done) .done)
def c27289 : Cut := ⟨27289,[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]⟩
def f27289 : AnnotatedLeaf := [⟨⟨7311186936992256,[0, 2, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨64746407100935680,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩]
def t27289 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (2,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done) .done))
def c29703 : Cut := ⟨29703,[(56593902016227524,58951981266903670),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f29703 : AnnotatedLeaf := [⟨⟨19021684430492928,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨53035909607435008,[5, 0, 9, 2, 10, 1]⟩,.terminal⟩]
def t29703 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done))
def c32366 : Cut := ⟨32366,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f32366 : AnnotatedLeaf := [⟨⟨31888359323355392,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨40169234714572544,[1, 4, 12, 9, 0, 2]⟩,.terminal⟩]
def t32366 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (2,0) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done) .done)
def c32396 : Cut := ⟨32396,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(3229080932824645,4305441243766194)]⟩
def f32396 : AnnotatedLeaf := [⟨⟨38850382831525888,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨33207211206402048,[10, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩]
def t32396 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (0,3) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)) .done)
def c277 : Cut := ⟨277,[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-8452837125377121,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9352542479927165),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f277 : AnnotatedLeaf := [⟨⟨41690367827166720,[4, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨15629344134327296,[4, 5, 2, 1, 7]⟩,.terminal⟩,⟨⟨14737882076433920,[4, 0, 5, 1, 7]⟩,.terminal⟩]
def t277 : CornerProof.Search := (.branch (0,0) .done (.branch (0,3) (.branch (0,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done) .done))
def c362 : Cut := ⟨362,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1345450388676937)]⟩
def f362 : AnnotatedLeaf := [⟨⟨48686710849466880,[2, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21038254006319872,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2332629182141184,[7, 12, 0, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t362 : CornerProof.Search := (.branch (1,1) (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) .done .done))) .done) .done)
def c1472 : Cut := ⟨1472,[(70742377520284405,71921417145622478),(343763740762632019,343984810692382908),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f1472 : AnnotatedLeaf := [⟨⟨20390678016091136,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42519695930366464,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9147220091470336,[2, 1, 5, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t1472 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done (.branch (1,3) .done (.branch (0,0) .done (.branch (1,0) .done .done)))) .done)
def cuts : List Cut := [c26734,c27289,c29703,c32366,c32396,c277,c362,c1472]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26734,t26734,c26734.box),(f27289,t27289,c27289.box),(f29703,t29703,c29703.box),(f32366,t32366,c32366.box),(f32396,t32396,c32396.box),(f277,t277,c277.box),(f362,t362,c362.box),(f1472,t1472,c1472.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26734 : FifthStrict.CornerKernel.rawCheck f26734 t26734 c26734.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26734 : StrictCut c26734 := physical c26734 f26734 t26734 check26734
theorem check27289 : FifthStrict.CornerKernel.rawCheck f27289 t27289 c27289.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27289 : StrictCut c27289 := physical c27289 f27289 t27289 check27289
theorem check29703 : FifthStrict.CornerKernel.rawCheck f29703 t29703 c29703.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29703 : StrictCut c29703 := physical c29703 f29703 t29703 check29703
theorem check32366 : FifthStrict.CornerKernel.rawCheck f32366 t32366 c32366.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32366 : StrictCut c32366 := physical c32366 f32366 t32366 check32366
theorem check32396 : FifthStrict.CornerKernel.rawCheck f32396 t32396 c32396.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32396 : StrictCut c32396 := physical c32396 f32396 t32396 check32396
theorem check277 : FifthStrict.CornerKernel.rawCheck f277 t277 c277.box = true := check_of_batch batchCheckOK 5 rfl
theorem area277 : StrictCut c277 := physical c277 f277 t277 check277
theorem check362 : FifthStrict.CornerKernel.rawCheck f362 t362 c362.box = true := check_of_batch batchCheckOK 6 rfl
theorem area362 : StrictCut c362 := physical c362 f362 t362 check362
theorem check1472 : FifthStrict.CornerKernel.rawCheck f1472 t1472 c1472.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1472 : StrictCut c1472 := physical c1472 f1472 t1472 check1472
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26734
  · exact area27289
  · exact area29703
  · exact area32366
  · exact area32396
  · exact area277
  · exact area362
  · exact area1472
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0182
