import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree25865
def cn00 : Cut := ⟨25865,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨4760635838717624,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9151380951976144,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨34899255465433855,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9448384196086786,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨116803630553224,[0, 6, 2, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13681133955160300,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn00 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨25865,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨4760635838717624,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9151380951976144,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨34899255465433855,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9448384196086786,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨116803630553224,[0, 6, 2, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13681133955160300,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩]
def tn01 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨25865,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 8 (-1076360310941549) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 8 (-1076360310941549) splitn0 arean00 arean01
def cn1 : Cut := ⟨25865,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨4760635838717624,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9151380951976144,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨34899255465433855,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9448384196086786,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨116803630553224,[0, 6, 2, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13681133955160300,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨25865,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (3537118876014220) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (3537118876014220) splitn arean0 arean1
end FifthStrict.CloudFourTree25865
