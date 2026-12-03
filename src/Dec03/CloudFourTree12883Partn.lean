import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree12883
def cn0 : Cut := ⟨12883,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨7067102146119746,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨5547416134771130,[4, 0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨22985760729125629,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23680878649473714,[4, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨12776436378437714,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,1) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨12883,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,8842797190035550),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨7067102146119746,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5547416134771130,[4, 0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨22985760729125629,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23680878649473714,[4, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨12776436378437714,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨12883,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,8842797190035550),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨7067102146119746,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5547416134771130,[4, 0, 9, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22985760729125629,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23680878649473714,[4, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12776436378437714,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨12883,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,8842797190035550),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn10 : WormCoverage.split cn10.box 8 (-2152720621883098) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 8 (-2152720621883098) splitn10 arean100 arean101
def cn11 : Cut := ⟨12883,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(8842797190035550,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨7067102146119746,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨5547416134771130,[4, 0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨22985760729125629,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23680878649473714,[4, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨12776436378437714,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨12883,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 2 (8842797190035550) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 2 (8842797190035550) splitn1 arean10 arean11
def cn : Cut := ⟨12883,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree12883
