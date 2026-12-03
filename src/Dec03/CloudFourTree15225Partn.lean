import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15225
def cn00 : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨6843258393931802,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨345357636359623,[9, 6, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨7585691851798549,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨8116471475658066,[6, 2, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨39155479964222377,[4, 0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨5849375350235137,[2, 7, 1, 4, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨4161959365722378,[2, 7, 1, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) (.branch (0,0) .done (.branch (1,3) .done .done))) .done))
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn0100 : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def fn0100 : AnnotatedLeaf := [⟨⟨42795075859682746,[4, 9, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨4726094310439603,[9, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨24536423867805586,[9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩]
def tn0100 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done) .done)))
theorem checkn0100 : CornerKernel.rawCheck fn0100 tn0100 cn0100.box = true := by decide +kernel
theorem arean0100 : StrictCut cn0100 := physical cn0100 fn0100 tn0100 checkn0100
def cn0101 : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def fn0101 : AnnotatedLeaf := [⟨⟨20946122107178885,[0, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18620930553102097,[12, 0, 6, 2, 1, 11, 3]⟩,(.rotate 2 .terminal)⟩,⟨⟨19759732011869242,[0, 9, 6, 2, 10, 1, 3, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1397720895334454,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11333088470443255,[0, 9, 6, 2, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def tn0101 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
theorem checkn0101 : CornerKernel.rawCheck fn0101 tn0101 cn0101.box = true := by decide +kernel
theorem arean0101 : StrictCut cn0101 := physical cn0101 fn0101 tn0101 checkn0101
def cn010 : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn010 : WormCoverage.split cn010.box 7 (-4079545190056918) = some (cn0100.box,cn0101.box) := by decide +kernel
theorem arean010 : StrictCut cn010 :=
  CloudFourSplit.join cn010 cn0100 cn0101 7 (-4079545190056918) splitn010 arean0100 arean0101
def cn0110 : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def fn0110 : AnnotatedLeaf := [⟨⟨12211660413525886,[9, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨9578308145420030,[9, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨4484133268341149,[9, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨8561803195542027,[9, 6, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨3150512430762232,[9, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1967442172925104,[9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨20455812261385704,[9, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨11647922150025799,[6, 2, 1, 3, 8, 5, 4, 9]⟩,(.rotate 1 .terminal)⟩]
def tn0110 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done (.branch (0,0) .done .done)))
theorem checkn0110 : CornerKernel.rawCheck fn0110 tn0110 cn0110.box = true := by decide +kernel
theorem arean0110 : StrictCut cn0110 := physical cn0110 fn0110 tn0110 checkn0110
def cn0111 : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def fn0111 : AnnotatedLeaf := [⟨⟨7058713849540197,[12, 0, 6, 2, 1, 11, 3]⟩,(.rotate 2 .terminal)⟩,⟨⟨20185014923074776,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10658813641516204,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31138087783463064,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨3016963840333692,[2, 7, 1, 11, 3, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩]
def tn0111 : CornerProof.Search := (.branch (2,3) .done .done)
theorem checkn0111 : CornerKernel.rawCheck fn0111 tn0111 cn0111.box = true := by decide +kernel
theorem arean0111 : StrictCut cn0111 := physical cn0111 fn0111 tn0111 checkn0111
def cn011 : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn011 : WormCoverage.split cn011.box 7 (-4079545190056918) = some (cn0110.box,cn0111.box) := by decide +kernel
theorem arean011 : StrictCut cn011 :=
  CloudFourSplit.join cn011 cn0110 cn0111 7 (-4079545190056918) splitn011 arean0110 arean0111
def cn01 : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 5 (-14958332363542032) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 5 (-14958332363542032) splitn01 arean010 arean011
def cn0 : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 3 (-14958332363542032) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 3 (-14958332363542032) splitn0 arean00 arean01
def cn10 : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨4950431294965909,[4, 0, 6, 2, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨19120224054436993,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5461781742556734,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨30581003420835037,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨427323294465635,[4, 0, 6, 2, 7, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨11516830230667625,[2, 7, 10, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def tn10 : CornerProof.Search := (.branch (2,3) (.branch (1,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done) .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn110 : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨8875850807707062,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1944964384870689,[2, 1, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨31908732758795548,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15976706971760446,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1325683983151699,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨12025655131642489,[0, 6, 2, 10, 1, 11, 3, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn110 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) (.branch (0,0) (.branch (0,1) (.branch (1,1) (.branch (2,0) .done (.branch (0,3) .done .done)) (.branch (0,3) .done .done)) .done) .done) .done))
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨131244692974365,[0, 9, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5374188525782447,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7226150910271992,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨10294833440208061,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11802116610240493,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7718847807982868,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 3 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal))⟩,⟨⟨12095944924700229,[2, 7, 10, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17414267125767477,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def tn111 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (0,0) (.branch (2,3) (.branch (2,1) .done .done) .done) (.branch (1,3) (.branch (2,3) .done .done) .done)) .done) .done)
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn11 : WormCoverage.split cn11.box 5 (-14958332363542032) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 5 (-14958332363542032) splitn11 arean110 arean111
def cn1 : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 3 (-14958332363542032) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 3 (-14958332363542032) splitn1 arean10 arean11
def cn : Cut := ⟨15225,[(71355590902807024,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (3537118876014220) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (3537118876014220) splitn arean0 arean1
end FifthStrict.CloudFourTree15225
