import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree32710
def cn0 : Cut := ⟨32710,[(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨18489719871312118,[2, 8, 1, 6, 12, 0]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13899828032489471,[0, 9, 2, 1, 5, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8495668591618828,[2, 8, 1, 5, 6, 0, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10427331358857934,[0, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20745046183649582,[0, 9, 7, 2, 10, 3, 1, 11, 6]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨32710,[(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨18489719871312118,[2, 8, 1, 6, 12, 0]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13899828032489471,[0, 9, 2, 1, 5, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8495668591618828,[2, 8, 1, 5, 6, 0, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10427331358857934,[0, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20745046183649582,[0, 9, 7, 2, 10, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨32710,[(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨18489719871312118,[2, 8, 1, 6, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13899828032489471,[0, 9, 2, 1, 5, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8495668591618828,[2, 8, 1, 5, 6, 0, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10427331358857934,[0, 7, 2, 10, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20745046183649582,[0, 9, 7, 2, 10, 3, 1, 11, 6]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨32710,[(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 2 (10611356628042660) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 2 (10611356628042660) splitn1 arean10 arean11
def cn : Cut := ⟨32710,[(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree32710
