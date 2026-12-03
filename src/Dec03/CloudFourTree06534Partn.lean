import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree06534
def cn00 : Cut := ⟨6534,[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824647,-1614540466412324)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨21693950806084061,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11457321959517730,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11029594854722429,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6094268277569181,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨21782458140034532,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 8 true (.side 9 true) (.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal) .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨6534,[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-1614540466412324,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨21693950806084061,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11457321959517730,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11029594854722429,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨6094268277569181,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨21782458140034532,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 6 true (.side 4 true) (.cut 2 4 true (.side 0 true) .terminal .terminal) .terminal))⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨6534,[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824647,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 8 (-1614540466412324) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 8 (-1614540466412324) splitn0 arean00 arean01
def cn10 : Cut := ⟨6534,[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824647,-1614540466412324)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨21693950806084061,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11457321959517730,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11029594854722429,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6094268277569181,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨21782458140034532,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨6534,[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-1614540466412324,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨21693950806084061,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11457321959517730,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11029594854722429,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨6094268277569181,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨21782458140034532,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 6 true (.side 4 true) (.cut 2 4 true (.side 0 true) .terminal .terminal) .terminal))⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨6534,[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824647,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 8 (-1614540466412324) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 8 (-1614540466412324) splitn1 arean10 arean11
def cn : Cut := ⟨6534,[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824647,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-8159090380113836) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-8159090380113836) splitn arean0 arean1
end FifthStrict.CloudFourTree06534
