import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21913
def cn000 : Cut := ⟨21913,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨8914183502218534,[9, 8, 1, 4, 12]⟩,.terminal⟩,⟨⟨4399503429982957,[9, 2, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11603177350092779,[9, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨10494531344803515,[9, 2, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨6310604780847224,[9, 2, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30335593629982924,[0, 7, 8, 1, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def tn000 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨21913,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨17252850837305520,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4699712367937655,[0, 2, 10, 1, 5, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨224717443672395,[0, 7, 8, 1, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15323406074868496,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19683208720498408,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2269121090197679,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨12604577503447781,[0, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) .done .done)))
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨21913,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn00 : WormCoverage.split cn00.box 7 (-2719696793371279) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 7 (-2719696793371279) splitn00 arean000 arean001
def cn010 : Cut := ⟨21913,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨989661767706280,[9, 8, 1, 4, 12]⟩,.terminal⟩,⟨⟨8134099013195729,[9, 7, 8, 1, 5, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨25315561544578209,[9, 7, 8, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7636110061165531,[9, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨29982161651282185,[9, 2, 1, 6, 12]⟩,.terminal⟩]
def tn010 : CornerProof.Search := .done
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨21913,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨17252850837305520,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4699712367937655,[0, 2, 10, 1, 5, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨224717443672395,[0, 7, 8, 1, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15323406074868496,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19683208720498408,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2269121090197679,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨12604577503447781,[0, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (2,0) .done .done) (.branch (2,0) .done .done)))
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨21913,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 7 (-2719696793371279) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 7 (-2719696793371279) splitn01 arean010 arean011
def cn0 : Cut := ⟨21913,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-2719696793371279) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-2719696793371279) splitn0 arean00 arean01
def cn1 : Cut := ⟨21913,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨15452186686357140,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9187616194002027,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨47417791157568767,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21913,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree21913
