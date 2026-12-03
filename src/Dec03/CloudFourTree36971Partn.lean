import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36971
def cn0 : Cut := ⟨36971,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨9847350521028164,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨15957330020228593,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨24195458357629998,[0, 6, 2, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨14551344046800395,[4, 0, 6, 2, 7, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨7506111092240783,[0, 6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩]
def tn0 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,0) .done (.branch (1,0) .done .done)) (.branch (1,0) .done (.branch (0,0) .done .done))))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨36971,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨190991679607469,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨208670361804007,[4, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨24458471410573074,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨28918041402487769,[0, 6, 2, 7, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨12995239419844309,[0, 6, 2, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5141581501280420,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨144598262330884,[12, 0, 6, 2, 1]⟩,.terminal⟩]
def tn10 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn110 : Cut := ⟨36971,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨293572942933611,[2, 7, 10, 1, 3, 4, 9, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨15107061393549460,[9, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨675291058526349,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨344219127407,[2, 7, 1, 3, 12, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨10633889661582205,[4, 0, 6, 2, 1, 3]⟩,(.rotate 1 .terminal)⟩,⟨⟨19784411489165679,[9, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨8725545736763401,[9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16837477536279819,[0, 6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩]
def tn110 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done))
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨36971,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨6049120880255094,[0, 6, 2, 7, 1, 3, 12]⟩,.terminal⟩,⟨⟨14094524408988221,[0, 9, 6, 2, 7, 1, 3, 8, 5, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨898482393064033,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16582430297025965,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3728662068954717,[0, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨10818598834279518,[6, 2, 7, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨12047515880438466,[0, 6, 2, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨7838259274921919,[4, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def tn111 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (1,3) .done (.branch (1,0) (.branch (0,3) .done .done) (.branch (1,1) .done .done))) (.branch (1,0) (.branch (0,3) .done .done) (.branch (0,3) (.branch (1,3) .done .done) (.branch (0,1) (.branch (1,2) (.branch (0,2) (.branch (2,2) (.branch (1,3) .done .done) .done) .done) .done) .done)))))
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨36971,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn11 : WormCoverage.split cn11.box 7 (-4079545190056918) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 7 (-4079545190056918) splitn11 arean110 arean111
def cn1 : Cut := ⟨36971,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (-14958332363542032) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (-14958332363542032) splitn1 arean10 arean11
def cn : Cut := ⟨36971,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-14958332363542032) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-14958332363542032) splitn arean0 arean1
end FifthStrict.CloudFourTree36971
