import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18245
def cn0 : Cut := ⟨18245,[(4716158501352293,9432317002704587),(113187804032455044,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(2719696793371278,6799241983428195),(8610882487532388,14133554476856460),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨11267690943649471,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5693709191569189,[0, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13634519753461977,[0, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨7296275559349853,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20815222498022368,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13350176091875077,[0, 9, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨18245,[(4716158501352293,9432317002704587),(113187804032455044,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(6799241983428195,10878787173485113),(8610882487532388,11372218482194424),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨11267690943649471,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5693709191569189,[0, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨13634519753461977,[0, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨7296275559349853,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20815222498022368,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13350176091875077,[0, 9, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn10 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨18245,[(4716158501352293,9432317002704587),(113187804032455044,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(6799241983428195,10878787173485113),(11372218482194424,14133554476856460),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨12234405831455469,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14804297421280011,[0, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨7922261685880407,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22601070688433880,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14495558410878166,[0, 9, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn11 : CornerProof.Search := (.branch (0,1) (.branch (2,3) (.branch (2,1) .done (.branch (1,3) .done .done)) .done) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨18245,[(4716158501352293,9432317002704587),(113187804032455044,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(6799241983428195,10878787173485113),(8610882487532388,14133554476856460),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (11372218482194424) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (11372218482194424) splitn1 arean10 arean11
def cn : Cut := ⟨18245,[(4716158501352293,9432317002704587),(113187804032455044,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(2719696793371278,10878787173485113),(8610882487532388,14133554476856460),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (6799241983428195) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (6799241983428195) splitn arean0 arean1
end FifthStrict.CloudFourTree18245
