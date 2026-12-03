import Cloud.Middle.SnapshotCoverage
import Cloud.Middle.HybridToNativeGroup00
import Cloud.Middle.HybridToNativeGroup01
import Cloud.Middle.HybridToNativeGroup02
import Cloud.Middle.HybridToNativeGroup03
import Cloud.Middle.HybridToNativeGroup04
import Cloud.Middle.HybridToNativeGroup05
import Cloud.Middle.HybridToNativeGroup06
import Cloud.Middle.HybridToNativeGroup07
import Cloud.Middle.HybridToNativeGroup08
import Cloud.Middle.HybridToNativeGroup09
import Cloud.Middle.HybridToNativeGroup10
import Cloud.Middle.HybridToNativeGroup11
import Cloud.Middle.HybridToNativeGroup12
import Cloud.Middle.HybridToNativeGroup13
import Cloud.Middle.HybridToNativeGroup14
import Cloud.Middle.HybridToNativeGroup15
import Cloud.Middle.HybridToNativeGroup16
import Cloud.Middle.HybridToNativeGroup17
import Cloud.Middle.HybridToNativeGroup18
import Cloud.Middle.HybridToNativeGroup19
import Cloud.Middle.HybridToNativeGroup20
import Cloud.Middle.HybridToNativeGroup21
import Cloud.Middle.HybridToNativeGroup22
import Cloud.Middle.HybridToNativeGroup23
import Cloud.Middle.HybridToNativeGroup24
import Cloud.Middle.HybridToNativeGroup25
import Cloud.Middle.HybridToNativeGroup26
import Cloud.Middle.HybridToNativeGroup27
import Cloud.Middle.HybridToNativeGroup28
import Cloud.Middle.HybridToNativeGroup29
import Cloud.Middle.HybridToNativeGroup30
import Cloud.Middle.HybridToNativeGroup31
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeAll
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem shard_size : hybridView.shardRows.size = 1024 := by native_decide
theorem forward (n : Nat) (hi : n < 1024)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  by_cases h0 : n < 32
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup00.forward n (by omega) h0 id b p w eq lookup inside
  by_cases h1 : n < 64
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup01.forward n (by omega) h1 id b p w eq lookup inside
  by_cases h2 : n < 96
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup02.forward n (by omega) h2 id b p w eq lookup inside
  by_cases h3 : n < 128
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup03.forward n (by omega) h3 id b p w eq lookup inside
  by_cases h4 : n < 160
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup04.forward n (by omega) h4 id b p w eq lookup inside
  by_cases h5 : n < 192
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup05.forward n (by omega) h5 id b p w eq lookup inside
  by_cases h6 : n < 224
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup06.forward n (by omega) h6 id b p w eq lookup inside
  by_cases h7 : n < 256
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup07.forward n (by omega) h7 id b p w eq lookup inside
  by_cases h8 : n < 288
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup08.forward n (by omega) h8 id b p w eq lookup inside
  by_cases h9 : n < 320
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup09.forward n (by omega) h9 id b p w eq lookup inside
  by_cases h10 : n < 352
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup10.forward n (by omega) h10 id b p w eq lookup inside
  by_cases h11 : n < 384
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup11.forward n (by omega) h11 id b p w eq lookup inside
  by_cases h12 : n < 416
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup12.forward n (by omega) h12 id b p w eq lookup inside
  by_cases h13 : n < 448
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup13.forward n (by omega) h13 id b p w eq lookup inside
  by_cases h14 : n < 480
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup14.forward n (by omega) h14 id b p w eq lookup inside
  by_cases h15 : n < 512
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup15.forward n (by omega) h15 id b p w eq lookup inside
  by_cases h16 : n < 544
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup16.forward n (by omega) h16 id b p w eq lookup inside
  by_cases h17 : n < 576
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup17.forward n (by omega) h17 id b p w eq lookup inside
  by_cases h18 : n < 608
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup18.forward n (by omega) h18 id b p w eq lookup inside
  by_cases h19 : n < 640
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup19.forward n (by omega) h19 id b p w eq lookup inside
  by_cases h20 : n < 672
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup20.forward n (by omega) h20 id b p w eq lookup inside
  by_cases h21 : n < 704
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup21.forward n (by omega) h21 id b p w eq lookup inside
  by_cases h22 : n < 736
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup22.forward n (by omega) h22 id b p w eq lookup inside
  by_cases h23 : n < 768
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup23.forward n (by omega) h23 id b p w eq lookup inside
  by_cases h24 : n < 800
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup24.forward n (by omega) h24 id b p w eq lookup inside
  by_cases h25 : n < 832
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup25.forward n (by omega) h25 id b p w eq lookup inside
  by_cases h26 : n < 864
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup26.forward n (by omega) h26 id b p w eq lookup inside
  by_cases h27 : n < 896
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup27.forward n (by omega) h27 id b p w eq lookup inside
  by_cases h28 : n < 928
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup28.forward n (by omega) h28 id b p w eq lookup inside
  by_cases h29 : n < 960
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup29.forward n (by omega) h29 id b p w eq lookup inside
  by_cases h30 : n < 992
  · exact FifthStrict.CloudMiddle.HybridToNativeGroup30.forward n (by omega) h30 id b p w eq lookup inside
  exact FifthStrict.CloudMiddle.HybridToNativeGroup31.forward n (by omega) hi id b p w eq lookup inside
theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (inside : Later.member (nativeCoord p) reachableHybrid) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  obtain ⟨k,b,lookup,hit⟩ := inside
  have hi := part_lt (reachableHybrid_lookup lookup).2
  rw [shard_size] at hi
  exact forward k.1 hi k b p w rfl lookup hit
#print axioms carries
end FifthStrict.CloudMiddle.HybridToNativeAll
