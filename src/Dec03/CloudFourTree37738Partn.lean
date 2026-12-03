import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37738
def cn : Cut := ⟨37738,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,3979258735515997),(-13598483966856393,-13258521867684984),(-7534522176590841,-7265432098855454),(-14278408165199213,-13938446066027803),(-9149062643003164,-8879972565267777),(-3399620991714099,-3059658892542689),(-1345450388676937,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨2673462404577666,[4, 0, 6, 2, 7, 10, 1, 3]⟩,(.rotate 1 .terminal)⟩,⟨⟨6983005450517332,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨1553384103935038,[12, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨1718003640517737,[12, 0, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5553672962165365,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨14623616285787345,[12, 0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨24874955391694804,[12, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9465188594011994,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4612305204720650,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,0) (.branch (0,0) (.branch (2,0) .done (.branch (2,3) .done .done)) .done) .done)) (.branch (0,0) (.branch (1,0) (.branch (0,3) (.branch (1,2) (.branch (0,2) (.branch (0,1) (.branch (1,1) .done .done) .done) .done) .done) .done) (.branch (1,2) (.branch (1,1) (.branch (0,2) (.branch (0,3) .done .done) .done) (.branch (0,2) (.branch (2,0) (.branch (0,1) (.branch (0,3) .done .done) .done) (.branch (0,3) .done .done)) .done)) .done)) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37738
