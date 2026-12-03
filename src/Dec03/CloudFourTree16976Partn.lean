import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree16976
def cn00 : Cut := ⟨16976,[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-16662471944540890,-14789397837919737),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨35107908461149028,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14742803524117366,[0, 9, 5, 6, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3970702878809770,[0, 8, 5, 6, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18236179173851769,[0, 9, 5, 6, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def tn00 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done .done))
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨16976,[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-14789397837919737,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨37155337427613237,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15602576843156623,[0, 9, 5, 6, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19299679767158074,[0, 9, 5, 6, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨16976,[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-16662471944540890,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
theorem splitn0 : WormCoverage.split cn0.box 6 (-14789397837919737) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 6 (-14789397837919737) splitn0 arean00 arean01
def cn1 : Cut := ⟨16976,[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-16662471944540890,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨37155337427613237,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15602576843156623,[0, 9, 5, 6, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19299679767158074,[0, 9, 5, 6, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨16976,[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-19037877553598949,-13598483966856393),(-16662471944540890,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-16318180760227671) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-16318180760227671) splitn arean0 arean1
end FifthStrict.CloudFourTree16976
