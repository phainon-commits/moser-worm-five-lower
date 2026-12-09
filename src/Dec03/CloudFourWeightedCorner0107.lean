import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0107
def c17039 : Cut := ⟨17039,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f17039 : AnnotatedLeaf := [⟨⟨2288321052301867,[0, 5, 3, 4, 10]⟩,.terminal⟩,⟨⟨10073118204133662,[0, 5, 12, 3, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828861797889441,[0, 2, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨52867292983602964,[0, 5, 1, 7, 10]⟩,.terminal⟩]
def t17039 : CornerProof.Search := (.branch (2,3) .done .done)
def c17185 : Cut := ⟨17185,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17185 : AnnotatedLeaf := [⟨⟨23386350390931844,[4, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8818615532763095,[8, 5, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨8443093505954405,[4, 0, 8, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31409534608278590,[8, 5, 10, 1, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩]
def t17185 : CornerProof.Search := (.branch (0,0) .done .done)
def c17194 : Cut := ⟨17194,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17194 : AnnotatedLeaf := [⟨⟨9517248990190487,[9, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5039060905703031,[9, 2, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15021713682825836,[9, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨42479570459208580,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t17194 : CornerProof.Search := (.branch (1,3) .done .done)
def c17279 : Cut := ⟨17279,[(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(0,5439393586742556),(0,3494557682507001),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]⟩
def f17279 : AnnotatedLeaf := [⟨⟨14884126783538755,[0, 2, 1, 11, 6, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨6785901139167523,[0, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11102562835505995,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39285003279715660,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t17279 : CornerProof.Search := (.branch (1,0) .done .done)
def c17324 : Cut := ⟨17324,[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)]⟩
def f17324 : AnnotatedLeaf := [⟨⟨9853740876697824,[0, 9, 8, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨8680358906494283,[0, 2, 10, 1, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22331310817815858,[0, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31192183436919970,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t17324 : CornerProof.Search := (.branch (0,3) .done .done)
def c17360 : Cut := ⟨17360,[(0,2358079250676146),(120262041784483484,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,19037877553598947),(8610882487532388,15069044353181679),(0,1359848396685639),(4305441243766194,6458161865649291)]⟩
def f17360 : AnnotatedLeaf := [⟨⟨15906083163751977,[0, 9, 3, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17017007917286451,[0, 9, 8, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1984497773088318,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37150005183801188,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t17360 : CornerProof.Search := (.branch (1,3) .done .done)
def c17381 : Cut := ⟨17381,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f17381 : AnnotatedLeaf := [⟨⟨17158869936454335,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20200981949164858,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1373957453742250,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33323784698566490,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t17381 : CornerProof.Search := (.branch (2,3) .done .done)
def c17382 : Cut := ⟨17382,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-679655153301080),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f17382 : AnnotatedLeaf := [⟨⟨17158869936454335,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20200981949164858,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1373957453742250,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33323784698566490,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t17382 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c17039,c17185,c17194,c17279,c17324,c17360,c17381,c17382]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17039,t17039,c17039.box),(f17185,t17185,c17185.box),(f17194,t17194,c17194.box),(f17279,t17279,c17279.box),(f17324,t17324,c17324.box),(f17360,t17360,c17360.box),(f17381,t17381,c17381.box),(f17382,t17382,c17382.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17039 : FifthStrict.CornerKernel.rawCheck f17039 t17039 c17039.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17039 : StrictCut c17039 := physical c17039 f17039 t17039 check17039
theorem check17185 : FifthStrict.CornerKernel.rawCheck f17185 t17185 c17185.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17185 : StrictCut c17185 := physical c17185 f17185 t17185 check17185
theorem check17194 : FifthStrict.CornerKernel.rawCheck f17194 t17194 c17194.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17194 : StrictCut c17194 := physical c17194 f17194 t17194 check17194
theorem check17279 : FifthStrict.CornerKernel.rawCheck f17279 t17279 c17279.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17279 : StrictCut c17279 := physical c17279 f17279 t17279 check17279
theorem check17324 : FifthStrict.CornerKernel.rawCheck f17324 t17324 c17324.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17324 : StrictCut c17324 := physical c17324 f17324 t17324 check17324
theorem check17360 : FifthStrict.CornerKernel.rawCheck f17360 t17360 c17360.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17360 : StrictCut c17360 := physical c17360 f17360 t17360 check17360
theorem check17381 : FifthStrict.CornerKernel.rawCheck f17381 t17381 c17381.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17381 : StrictCut c17381 := physical c17381 f17381 t17381 check17381
theorem check17382 : FifthStrict.CornerKernel.rawCheck f17382 t17382 c17382.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17382 : StrictCut c17382 := physical c17382 f17382 t17382 check17382
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17039
  · exact area17185
  · exact area17194
  · exact area17279
  · exact area17324
  · exact area17360
  · exact area17381
  · exact area17382
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0107
