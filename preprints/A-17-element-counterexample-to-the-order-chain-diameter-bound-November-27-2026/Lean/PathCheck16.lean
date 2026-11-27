import DataRow16
namespace StanleyGraph
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
private theorem pc16_0 : (List.range' 0 64).all (pathOk row16)=true := by rfl
private theorem pc16_64 : (List.range' 64 64).all (pathOk row16)=true := by rfl
private theorem pc16_128 : (List.range' 128 64).all (pathOk row16)=true := by rfl
private theorem pc16_192 : (List.range' 192 64).all (pathOk row16)=true := by rfl
private theorem pc16_256 : (List.range' 256 64).all (pathOk row16)=true := by rfl
private theorem pc16_320 : (List.range' 320 64).all (pathOk row16)=true := by rfl
private theorem pc16_384 : (List.range' 384 64).all (pathOk row16)=true := by rfl
private theorem pc16_448 : (List.range' 448 64).all (pathOk row16)=true := by rfl
private theorem pc16_512 : (List.range' 512 64).all (pathOk row16)=true := by rfl
private theorem pc16_576 : (List.range' 576 64).all (pathOk row16)=true := by rfl
private theorem pc16_640 : (List.range' 640 64).all (pathOk row16)=true := by rfl
private theorem pc16_704 : (List.range' 704 64).all (pathOk row16)=true := by rfl
private theorem pc16_768 : (List.range' 768 64).all (pathOk row16)=true := by rfl
private theorem pc16_832 : (List.range' 832 64).all (pathOk row16)=true := by rfl
private theorem pc16_896 : (List.range' 896 64).all (pathOk row16)=true := by rfl
private theorem pc16_960 : (List.range' 960 12).all (pathOk row16)=true := by rfl
theorem checkedPath16 : ∀ i<972, (pathOk row16) i=true := by
  intro i hi
  by_cases h0 : i<64
  · exact chunk_sound pc16_0 (by omega) (by omega)
  by_cases h64 : i<128
  · exact chunk_sound pc16_64 (by omega) (by omega)
  by_cases h128 : i<192
  · exact chunk_sound pc16_128 (by omega) (by omega)
  by_cases h192 : i<256
  · exact chunk_sound pc16_192 (by omega) (by omega)
  by_cases h256 : i<320
  · exact chunk_sound pc16_256 (by omega) (by omega)
  by_cases h320 : i<384
  · exact chunk_sound pc16_320 (by omega) (by omega)
  by_cases h384 : i<448
  · exact chunk_sound pc16_384 (by omega) (by omega)
  by_cases h448 : i<512
  · exact chunk_sound pc16_448 (by omega) (by omega)
  by_cases h512 : i<576
  · exact chunk_sound pc16_512 (by omega) (by omega)
  by_cases h576 : i<640
  · exact chunk_sound pc16_576 (by omega) (by omega)
  by_cases h640 : i<704
  · exact chunk_sound pc16_640 (by omega) (by omega)
  by_cases h704 : i<768
  · exact chunk_sound pc16_704 (by omega) (by omega)
  by_cases h768 : i<832
  · exact chunk_sound pc16_768 (by omega) (by omega)
  by_cases h832 : i<896
  · exact chunk_sound pc16_832 (by omega) (by omega)
  by_cases h896 : i<960
  · exact chunk_sound pc16_896 (by omega) (by omega)
  exact chunk_sound pc16_960 (by omega) (by omega)

theorem checkedBalls16 : ∀ b≤5, getB row16 b=ball row16 b := by
  intro b hb
  interval_cases b <;> rfl

end StanleyGraph
