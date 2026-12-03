import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27638
def cn00 : Cut := ⟨27638,[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-14520686062553049,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨14703335830129920,[12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37244479282045696,[11, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20109778925752320,[9, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn010 : Cut := ⟨27638,[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨8074136206125374,[0, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8011806459340161,[0, 9, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4554306268064609,[8, 10, 1, 11, 4, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7290712785147719,[0, 9, 7, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36426049886376718,[0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7700582432873352,[0, 9, 7, 8, 10, 1, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn010 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done))
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨27638,[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨9040239974446284,[0, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8970452215842791,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨5099247836467529,[8, 10, 1, 11, 4, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8163076703176881,[0, 9, 7, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨40784577307994449,[0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done)
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨27638,[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
theorem splitn01 : WormCoverage.split cn01.box 6 (-15069044353181680) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 6 (-15069044353181680) splitn01 arean010 arean011
def cn0 : Cut := ⟨27638,[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
theorem splitn0 : WormCoverage.split cn0.box 3 (-19037877553598949) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 3 (-19037877553598949) splitn0 arean00 arean01
def cn1 : Cut := ⟨27638,[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨8074136206125374,[0, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8011806459340161,[0, 9, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4554306268064609,[8, 10, 1, 11, 4, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7290712785147719,[0, 9, 7, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36426049886376718,[0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7700582432873352,[0, 9, 7, 8, 10, 1, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done (.branch (2,0) .done (.branch (2,1) .done .done))) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨27638,[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-13598483966856393) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-13598483966856393) splitn arean0 arean1
end FifthStrict.CloudFourTree27638
