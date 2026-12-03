import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree04596
def cn00 : Cut := ⟨4596,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,5305678314021330),(0,679924198342819),(-8610882487532389,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨13177302648049354,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12383585798651616,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12837625912490178,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14098686564640074,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19560393114096711,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def tn00 : CornerProof.Search := (.branch (0,1) .done .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨4596,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,5305678314021330),(0,679924198342819),(-8610882487532389,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨12832801269646061,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12059834990830378,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12502004887429077,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13730096946193884,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1883840808207112,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19049015135621420,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def tn01 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) (.branch (0,0) (.branch (2,3) .done .done) .done) .done))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨4596,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,5305678314021330),(0,679924198342819),(-8610882487532389,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 8 (-2152720621883098) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 8 (-2152720621883098) splitn0 arean00 arean01
def cn1 : Cut := ⟨4596,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(5305678314021330,10611356628042660),(0,679924198342819),(-8610882487532389,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨12832801269646061,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12059834990830378,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12502004887429077,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 3 9 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13730096946193884,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1883840808207112,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19049015135621420,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨4596,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,10611356628042660),(0,679924198342819),(-8610882487532389,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (5305678314021330) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (5305678314021330) splitn arean0 arean1
end FifthStrict.CloudFourTree04596
