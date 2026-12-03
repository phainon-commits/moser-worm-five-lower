import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree28283
def cn0 : Cut := ⟨28283,[(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(16318180760227669,20866213261809774),(8610882487532388,12097278206362714),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2610674374167834),(2152720621883097,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨24522228641373073,[0, 9, 2, 10, 3, 5, 4, 6, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨16361084700047895,[0, 9, 1, 11, 5, 4, 6]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨27735827780732289,[0, 1, 11, 5, 4, 6, 12]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3438452915774676,[0, 2, 3, 5, 6, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨28283,[(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(16318180760227669,18592197011018721),(8610882487532388,12097278206362714),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2610674374167834,5221348748335668),(2152720621883097,4305441243766194)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨24522228641373073,[0, 9, 2, 10, 3, 5, 4, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16361084700047895,[0, 9, 1, 11, 5, 4, 6]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨27735827780732289,[0, 1, 11, 5, 4, 6, 12]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3438452915774676,[0, 2, 3, 5, 6, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨28283,[(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(18592197011018721,20866213261809774),(8610882487532388,12097278206362714),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2610674374167834,5221348748335668),(2152720621883097,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨24522228641373073,[0, 9, 2, 10, 3, 5, 4, 6, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨16361084700047895,[0, 9, 1, 11, 5, 4, 6]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨27735827780732289,[0, 1, 11, 5, 4, 6, 12]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3438452915774676,[0, 2, 3, 5, 6, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨28283,[(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(16318180760227669,20866213261809774),(8610882487532388,12097278206362714),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2610674374167834,5221348748335668),(2152720621883097,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 3 (18592197011018721) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 3 (18592197011018721) splitn1 arean10 arean11
def cn : Cut := ⟨28283,[(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(16318180760227669,20866213261809774),(8610882487532388,12097278206362714),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,5221348748335668),(2152720621883097,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 7 (2610674374167834) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (2610674374167834) splitn arean0 arean1
end FifthStrict.CloudFourTree28283
