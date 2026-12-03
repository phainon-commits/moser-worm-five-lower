import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35546
def cn0 : Cut := ⟨35546,[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨8698801615342727,[0, 2, 1, 7]⟩,.terminal⟩,⟨⟨23459243901731856,[0, 8, 2, 1, 3, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨39899548520853352,[0, 8, 2, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) (.branch (0,0) (.branch (0,1) .done (.branch (1,1) .done .done)) .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨35546,[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 3, 4, 12]⟩,.terminal⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨35546,[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨11036847224352717,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨6072177502835202,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11094457631016401,[0, 8, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨43854111679723614,[0, 9, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨35546,[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 7 (-2719696793371279) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 7 (-2719696793371279) splitn1 arean10 arean11
def cn : Cut := ⟨35546,[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree35546
