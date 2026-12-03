import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree16652
def cn : Cut := ⟨16652,[(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,9518938776799473),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨10234181324423257,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨6064420938158188,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 3 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2310456225950421,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20105984617005102,[0, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11518410630257027,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨21824140302133937,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree16652
