import Dec03.TerminalFourNative
import Dec03.FastRows00
import FrozenMixed_5091

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.TerminalFourNativePilot
def c292 : Cut := ⟨292,[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-20690987207508043,-16318180760227671),(-10960374384334558,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3135510544086695)]⟩
theorem box292 : c292.box = FifthStrict.Endpoint.FastRows00.b292 := by decide +kernel
theorem area292 : StrictCut c292 := by
  intro p w inside
  rw [box292] at inside
  exact FifthStrict.Endpoint.fast_strict _ p w FifthStrict.Endpoint.FastRows00.cert292 inside
def c3238 : Cut := ⟨3238,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
theorem lookup3238 : FrozenMixed_5091.row66.cuts[0]? = some c3238.box := by
  rw [FrozenMixed_5091.row66_cuts]
  decide +kernel
theorem area3238 : StrictCut c3238 := by
  intro p w inside
  exact FrozenMixed_5091.row66_excludes p w ⟨0,c3238.box,lookup3238,inside⟩
def c1 : Cut := ⟨1,[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,5830284417120105),(-16318180760227671,-10878787173485114),(740347103031406,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f1 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t1 : CornerProof.Search := .done
theorem check1 : FifthStrict.CornerKernel.rawCheck f1 t1 c1.box = true := by decide +kernel
theorem area1 : StrictCut c1 := physical c1 f1 t1 check1
def c263 : Cut := ⟨263,[(66026219018932111,70742377520284405),(17685594380071100,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10359917732640563),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f263 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 4]⟩,.terminal⟩]
def t263 : CornerProof.Search := (.branch (2,3) .done .done)
theorem check263 : FifthStrict.CornerKernel.rawCheck f263 t263 c263.box = true := by decide +kernel
theorem area263 : StrictCut c263 := physical c263 f263 t263 check263
def cuts : List Cut := [c292,c3238,c1,c263]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact area292
  · exact area3238
  · exact area1
  · exact area263
#print axioms covers
end FifthStrict.TerminalFourNativePilot
