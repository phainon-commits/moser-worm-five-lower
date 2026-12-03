import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree19501
def cn0 : Cut := ⟨19501,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨13077684031009971,[4, 0, 6, 2, 7, 12, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1092231716604342,[4, 0, 6, 2, 12, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14247741407939790,[2, 1, 5, 11, 6]⟩,.terminal⟩,⟨⟨8139023637210964,[4, 0, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨16860747349677908,[4, 0, 6, 2, 1, 9, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4273007328056188,[4, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8101924640805349,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5746588801069110,[5, 0, 2, 7, 1]⟩,.terminal⟩,⟨⟨518645125554309,[2, 1, 10, 0, 6]⟩,.terminal⟩]
def tn0 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,3) (.branch (0,3) (.branch (2,1) (.branch (1,3) .done .done) .done) .done) .done)) (.branch (0,1) (.branch (0,0) .done .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨19501,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨13077684031009971,[4, 0, 6, 2, 7, 12, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1092231716604342,[4, 0, 6, 2, 12, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14247741407939790,[2, 1, 5, 11, 6]⟩,.terminal⟩,⟨⟨8139023637210964,[4, 0, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨16860747349677908,[4, 0, 6, 2, 1, 9, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4273007328056188,[4, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8101924640805349,[4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5746588801069110,[5, 0, 2, 7, 1]⟩,.terminal⟩,⟨⟨518645125554309,[2, 1, 10, 0, 6]⟩,.terminal⟩]
def tn10 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done .done) (.branch (2,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn110 : Cut := ⟨19501,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨13077684031009971,[4, 0, 6, 2, 7, 12, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1092231716604342,[4, 0, 6, 2, 12, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14247741407939790,[2, 1, 5, 11, 6]⟩,.terminal⟩,⟨⟨8139023637210964,[4, 0, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨16860747349677908,[4, 0, 6, 2, 1, 9, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4273007328056188,[4, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8101924640805349,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5746588801069110,[5, 0, 2, 7, 1]⟩,.terminal⟩,⟨⟨518645125554309,[2, 1, 10, 0, 6]⟩,.terminal⟩]
def tn110 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨19501,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨13278963370833862,[4, 0, 6, 2, 7, 12, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14467029163919482,[2, 1, 5, 11, 6]⟩,.terminal⟩,⟨⟨8264291788714266,[4, 0, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨17120252020950999,[4, 0, 6, 2, 1, 9, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4338773414162443,[4, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8226621799655292,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5835034859054289,[5, 0, 2, 7, 1]⟩,.terminal⟩,⟨⟨526627620637301,[2, 1, 10, 0, 6]⟩,.terminal⟩]
def tn111 : CornerProof.Search := (.branch (0,1) (.branch (2,3) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done)
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨19501,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388)]⟩
theorem splitn11 : WormCoverage.split cn11.box 8 (4305441243766194) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 8 (4305441243766194) splitn11 arean110 arean111
def cn1 : Cut := ⟨19501,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (-16318180760227671) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (-16318180760227671) splitn1 arean10 arean11
def cn : Cut := ⟨19501,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-5439393586742557) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-5439393586742557) splitn arean0 arean1
end FifthStrict.CloudFourTree19501
