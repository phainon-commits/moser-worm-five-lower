import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37729
def cn0 : Cut := ⟨37729,[(61310060517579817,61604820423914335),(208358408790212653,208468943755088098),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(6969223033013899,7139204082599604),(-8879972565267777,-8745427526400083),(2549715743785573,2719696793371278),(-1883630544147711,-1749085505280018)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨38146891558791879,[0, 9, 2, 8, 10, 3, 1, 11, 4, 6, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25254443336645676,[0, 7, 2, 10, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6675919912267251,[0, 9, 2, 8, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1980339230223130,[0, 9, 8, 10, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨37729,[(61604820423914335,61899580330248853),(208358408790212653,208468943755088098),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6794524462818527),(6969223033013899,7139204082599604),(-8879972565267777,-8745427526400083),(2549715743785573,2719696793371278),(-1883630544147711,-1749085505280018)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨19061642718798504,[0, 9, 8, 10, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13558269116704024,[0, 9, 2, 8, 10, 3, 11, 4, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12399028682057044,[0, 9, 2, 8, 10, 3, 1, 11, 4, 6, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8688351675777073,[0, 2, 8, 10, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8391429473868212,[0, 7, 2, 10, 1, 11, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨5011736608895240,[0, 7, 2, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3425186990774451,[0, 7, 2, 10, 3, 11, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨1521948771053388,[0, 9, 8, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨37729,[(61604820423914335,61899580330248853),(208358408790212653,208468943755088098),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6794524462818527,-6727251943384680),(6969223033013899,7139204082599604),(-8879972565267777,-8745427526400083),(2549715743785573,2719696793371278),(-1883630544147711,-1749085505280018)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨28279785976867807,[0, 9, 8, 10, 1, 3, 4, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16334035114595654,[0, 7, 2, 8, 10, 1, 11, 4, 6, 12]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8807842517052518,[0, 2, 8, 10, 1, 3, 11, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨8001792091019755,[0, 9, 8, 10, 1, 3, 11, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7940259423263735,[0, 9, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2693878915128467,[0, 9, 8, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨37729,[(61604820423914335,61899580330248853),(208358408790212653,208468943755088098),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(6969223033013899,7139204082599604),(-8879972565267777,-8745427526400083),(2549715743785573,2719696793371278),(-1883630544147711,-1749085505280018)]⟩
theorem splitn1 : WormCoverage.split cn1.box 4 (-6794524462818527) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 4 (-6794524462818527) splitn1 arean10 arean11
def cn : Cut := ⟨37729,[(61310060517579817,61899580330248853),(208358408790212653,208468943755088098),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(6969223033013899,7139204082599604),(-8879972565267777,-8745427526400083),(2549715743785573,2719696793371278),(-1883630544147711,-1749085505280018)]⟩
theorem splitn : WormCoverage.split cn.box 0 (61604820423914335) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 0 (61604820423914335) splitn arean0 arean1
end FifthStrict.CloudFourTree37729
