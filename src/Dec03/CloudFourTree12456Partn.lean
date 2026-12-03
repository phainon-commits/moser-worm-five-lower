import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree12456
def cn000 : Cut := ⟨12456,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-1614540466412324)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨4482305743641159,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3565487214910265,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33821394915384436,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19083712740648127,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨670359507497405,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10434333915846540,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn0010 : Cut := ⟨12456,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-1614540466412324)]⟩
def fn0010 : AnnotatedLeaf := [⟨⟨4482305743641159,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3565487214910265,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33821394915384436,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19083712740648127,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨670359507497405,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10434333915846540,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def tn0010 : CornerProof.Search := .done
theorem checkn0010 : CornerKernel.rawCheck fn0010 tn0010 cn0010.box = true := by decide +kernel
theorem arean0010 : StrictCut cn0010 := physical cn0010 fn0010 tn0010 checkn0010
def cn0011 : Cut := ⟨12456,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-1614540466412324)]⟩
def fn0011 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def tn0011 : CornerProof.Search := .done
theorem checkn0011 : CornerKernel.rawCheck fn0011 tn0011 cn0011.box = true := by decide +kernel
theorem arean0011 : StrictCut cn0011 := physical cn0011 fn0011 tn0011 checkn0011
def cn001 : Cut := ⟨12456,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-1614540466412324)]⟩
theorem splitn001 : WormCoverage.split cn001.box 6 (-9687242798473938) = some (cn0010.box,cn0011.box) := by decide +kernel
theorem arean001 : StrictCut cn001 :=
  CloudFourSplit.join cn001 cn0010 cn0011 6 (-9687242798473938) splitn001 arean0010 arean0011
def cn00 : Cut := ⟨12456,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-3229080932824647,-1614540466412324)]⟩
theorem splitn00 : WormCoverage.split cn00.box 7 (-1359848396685640) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 7 (-1359848396685640) splitn00 arean000 arean001
def cn01 : Cut := ⟨12456,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-3229080932824647,-1614540466412324)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨4482305743641159,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3565487214910265,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33821394915384436,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19083712740648127,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨670359507497405,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10434333915846540,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨12456,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-3229080932824647,-1614540466412324)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (3537118876014220) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (3537118876014220) splitn0 arean00 arean01
def cn1 : Cut := ⟨12456,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-1614540466412324,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨4482305743641159,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3565487214910265,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨33821394915384436,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19083712740648127,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨670359507497405,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 5 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10434333915846540,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨12456,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-3229080932824647,0)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-1614540466412324) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-1614540466412324) splitn arean0 arean1
end FifthStrict.CloudFourTree12456
