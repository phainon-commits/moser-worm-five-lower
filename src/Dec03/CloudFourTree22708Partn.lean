import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22708
def cn0 : Cut := ⟨22708,[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10895905896100704,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨28384787723745733,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43672806314182202,[2, 3, 7, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨22708,[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-10895905896100704,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨21257667675887959,[0, 2, 10, 1, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3560406653687839,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1997305652137895,[0, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7203707571006271,[0, 9, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20819930257633578,[0, 2, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17218576227574392,[0, 9, 8, 5, 1, 3, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,1) (.branch (0,0) (.branch (1,3) .done .done) .done) .done) (.branch (0,0) (.branch (1,3) .done .done) .done)))) .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨22708,[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-10895905896100704,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨13275369860912572,[0, 5, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7569889268723753,[0, 9, 2, 5, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4723909812418749,[0, 9, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46488425095872860,[0, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨22708,[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10895905896100704,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (9518938776799473) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (9518938776799473) splitn1 arean10 arean11
def cn : Cut := ⟨22708,[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10895905896100704,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree22708
