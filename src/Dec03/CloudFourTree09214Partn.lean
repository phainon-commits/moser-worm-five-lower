import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree09214
def cn0 : Cut := ⟨9214,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-2719696793371279),(-8610882487532389,-244297581642727),(-5439393586742557,0),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨2937046423047935,[0, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30211640877170868,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12210831835462876,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5383450093727592,[2, 10, 1, 4, 12, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21314624808518662,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (2,1) (.branch (1,1) .done .done) .done))))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨9214,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-2719696793371279),(-8610882487532389,-244297581642727),(-5439393586742557,0),(0,2152720621883097)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨2937046423047935,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30211640877170868,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12210831835462876,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5383450093727592,[2, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21314624808518662,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (2,3) .done (.branch (1,1) .done .done))) .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨9214,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-10878787173485114,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-2719696793371279),(-8610882487532389,-244297581642727),(-5439393586742557,0),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-5439393586742557) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-5439393586742557) splitn arean0 arean1
end FifthStrict.CloudFourTree09214
